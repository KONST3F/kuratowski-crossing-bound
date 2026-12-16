#!/usr/bin/env python3
"""Prepare the exact offline Mathlib compatibility port for Lean 4.37.0.

This program never fetches anything, invokes a package manager, runs a Git hook,
or copies build caches. Its three inputs must already be on the local machine:
the pinned Git sources, the pinned built widget assets, and the Lean toolchain.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import tempfile

LOCKFILES = Path(__file__).resolve().parent
LEAN_RELEASE = "4.37.0"
LEAN_COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
LOCK_SHA = "a742c30512308e777f27828f974f6c3b805460e0ed0b6169d53ef55dfabc6b15"
PATCH_SHA = "00a9ae90a0981a6b2b27dd2d13f31248bf17f1989964e3f891f48556d9b00f61"
DEPENDENCIES = {
    "Mathlib": None,
    "Aesop": "aesop",
    "Batteries": "batteries",
    "Cli": "Cli",
    "ImportGraph": "importGraph",
    "LeanSearchClient": "LeanSearchClient",
    "Plausible": "plausible",
    "ProofWidgets": "proofwidgets",
    "Qq": "Qq",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def check_bytes(path, expected):
    data = path.read_bytes()
    if sha256(data) != expected:
        raise ValueError(f"SHA-256 mismatch: {path.name}")
    return data


def pinned_sources(checkout, revision, namespace, destination):
    """Extract *.lean only from immutable Git objects, not a working tree."""
    command = ["git", "-C", str(checkout), "archive", "--format=tar",
               revision, namespace, namespace + ".lean"]
    with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
        assert process.stdout is not None
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for entry in archive:
                path = PurePosixPath(entry.name)
                if (not entry.isfile() or path.suffix != ".lean" or
                        path.is_absolute() or ".." in path.parts or
                        path.parts[0] not in {namespace, namespace + ".lean"}):
                    continue
                stream = archive.extractfile(entry)
                assert stream is not None
                filename = destination.joinpath(*path.parts)
                filename.parent.mkdir(parents=True, exist_ok=True)
                with filename.open("xb") as target:
                    shutil.copyfileobj(stream, target)
        if process.wait():
            raise subprocess.CalledProcessError(process.returncode, command)
    if not (destination / (namespace + ".lean")).is_file():
        raise ValueError(f"Missing namespace root: {namespace}")


def prepare(source, packages, widgets, dest, lock):
    for ns, package in DEPENDENCIES.items():
        path = source if package is None else packages / package
        metadata = lock["upstream"][ns]
        check_bytes(path / "lake-manifest.json", metadata["manifest_sha"])
        revision = metadata["commit"]
        current = subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        if current != revision:
            raise ValueError(f"Incorrect dependency revision: {ns}")
        pinned_sources(path, revision, ns, dest)

    for asset in lock["widgets"]:
        name = PurePosixPath(asset["file"]).name
        payload = check_bytes(widgets / name, asset["sha256"])
        target = dest / "widget" / "js" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(payload)

    for filename, spec in lock["config"].items():
        data = spec["content"].encode("utf-8")
        if sha256(data) != spec["sha256"]:
            raise ValueError(f"Invalid lock checksum: {filename}")
        (dest / filename).write_bytes(data)

    for change in lock["changed"]:
        check_bytes(dest / change["file"], change["old_sha256"])
    patch = check_bytes(LOCKFILES / "compat.patch", PATCH_SHA)
    subprocess.run(["patch", "--batch", "--forward", "-p1"],
                   cwd=dest, input=patch, check=True)
    for change in lock["changed"]:
        check_bytes(dest / change["file"], change["new_sha256"])


def mathlib_imports(project):
    """Collect actual Mathlib imports from the Lean sources of the package."""
    declaration = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\b([^\n]*)",
                             re.MULTILINE)
    token = re.compile(r"\bMathlib(?:\.[A-Za-z0-9_']+)+\b")
    result = set()
    for path in sorted(project.rglob("*.lean")):
        if any(part.startswith(".") for part in path.relative_to(project).parts):
            continue
        data = path.read_text(encoding="utf-8")
        for group in declaration.findall(data):
            result.update(token.findall(group.split("--", 1)[0]))
    return sorted(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True,
                        help="local clone at the commit in inputs.json")
    parser.add_argument("--packages", type=Path,
                        help="directory of dependency Git clones (default: MATHLIB/.lake/packages)")
    parser.add_argument("--widgets", type=Path,
                        help="directory of prebuilt JS assets (default: PACKAGES/proofwidgets/widget/js)")
    parser.add_argument("--output", type=Path, required=True,
                        help="new directory for the offline Lean dependency workspace")
    parser.add_argument("--project", type=Path,
                        help="repository Lean source directory; supply to compile its Mathlib imports")
    parser.add_argument("--lean-bin", type=Path,
                        help="bin directory for the exact Lean 4.37.0 distribution")
    args = parser.parse_args()
    src = args.mathlib.resolve(strict=True)
    packages = (args.packages or (src / ".lake/packages")).resolve(strict=True)
    widgets = (args.widgets or (packages / "proofwidgets/widget/js")).resolve(strict=True)
    out = args.output.resolve()
    if out.exists():
        parser.error("--output must not already exist")
    if args.project and not args.lean_bin:
        parser.error("--project requires --lean-bin")
    lock = json.loads(check_bytes(LOCKFILES / "inputs.json", LOCK_SHA))
    project = args.project.resolve(strict=True) if args.project else None
    mathlib_targets = mathlib_imports(project) if project else []
    if project and not mathlib_targets:
        parser.error("no Mathlib imports found in --project")
    if args.lean_bin:
        lean_bin = args.lean_bin.resolve(strict=True)
        env = os.environ.copy()
        env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
            env.pop(key, None)
        version = subprocess.check_output([str(lean_bin / "lean"), "--version"],
                                          env=env, text=True)
        if f"version {LEAN_RELEASE}," not in version or f"commit {LEAN_COMMIT}," not in version:
            parser.error("Lean distribution does not match the pinned official release")
    with tempfile.TemporaryDirectory(prefix="mathlib-offline-", dir=out.parent) as temp:
        dest = Path(temp) / "prepared"
        dest.mkdir()
        prepare(src, packages, widgets, dest, lock)
        dest.rename(out)
    print(f"Prepared verified sources in {out}")
    if project:
        subprocess.run([str(lean_bin / "lake"), "--no-cache", "--fail-fast",
                        "build", *mathlib_targets], cwd=out, env=env, check=True)
        print(f"Lean library path: {out / '.lake/build/lib/lean'}")


if __name__ == "__main__":
    main()

