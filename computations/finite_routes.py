#!/usr/bin/env python3
"""Replay finite support checks for the two core drawings. Python stdlib only.

This checks dual routes, not simultaneous topological realizability.
The compact chord templates are subdivisions in a compressed graph; the
manuscript supplies the general, disjoint edge-to-path expansion.
"""
from collections import defaultdict
from itertools import combinations
from typing import Dict, Iterable, List, Set, Tuple

if not __debug__:
    raise SystemExit("Run this certificate without Python optimization (assertions must be enabled).")

FacePath = Tuple[str, ...]
Graph = Dict[str, Dict[str, str]]

def edge(u: str, v: str) -> str:
    return "".join(sorted((u, v)))


def face_dual(faces: Dict[str, str], carrier: Dict[str, str]) -> Graph:
    side_incidence = defaultdict(list)
    for f, verts in faces.items():
        assert len(verts) == len(set(verts)), f
        for u, v in zip(verts, verts[1:] + verts[:1]):
            side_incidence[edge(u, v)].append((f, u, v))
    adj: Graph = {f: {} for f in faces}
    for side, entries in side_incidence.items():
        assert len(entries) == 2, side
        (f, u, v), (g, x, y) = entries
        assert (u, v) == (y, x) and g not in adj[f], (side, entries)
        adj[f][g] = adj[g][f] = carrier.get(side, side)
    return adj


def shortest(adj: Graph, start: str, goals: Iterable[str]) -> List[FacePath]:
    goals = set(goals)
    q = [(start,)]
    while q:
        ans = [p for p in q if p[-1] in goals]
        if ans:
            return ans
        q = [p + (x,) for p in q for x in adj[p[-1]] if x not in p]
    raise ValueError("unreachable goal")


def crossed(adj: Graph, path: FacePath) -> List[str]:
    return [adj[a][b] for a, b in zip(path, path[1:])]


def toggles(path: FacePath) -> Set[str]:
    return {edge(a, b) for a, b in zip(path, path[1:])}


def target(faces: Dict[str, str], node: str) -> List[str]:
    return [f for f, vs in faces.items() if node in vs]


def fixed_costs(adj: Graph, first: List[str], last: List[str]) -> Dict[str, int]:
    all_edges = {edge(f, g) for f in adj for g in adj[f]}
    ids = first + sorted(all_edges.difference(first, last)) + last
    assert len(set(ids)) == len(ids) == len(all_edges)
    return {x: 2 ** i for i, x in enumerate(ids)}


def chosen(paths: List[FacePath], prices: Dict[str, int]) -> FacePath:
    def cost(p: FacePath) -> int:
        return sum(prices[e] for e in toggles(p))
    best = min(paths, key=cost)
    assert sum(cost(best) == cost(p) for p in paths) == 1
    return best


def subtree_paths_intersect_in_chain(paths: Iterable[FacePath]) -> None:
    for p, q in combinations(set(paths), 2):
        ps = [i for i, x in enumerate(p) if x in q]
        qs = [i for i, x in enumerate(q) if x in p]
        if ps:
            assert ps[-1] - ps[0] + 1 == len(ps), (p, q)
            assert qs[-1] - qs[0] + 1 == len(qs), (p, q)
            subp = tuple(p[i] for i in ps)
            subq = tuple(q[i] for i in qs)
            assert subp in (subq, subq[::-1]), (p, q)


def check_k5() -> None:
    fs = {
        **{"i"+str(i): "w"+str(i)+str((i+1)%4) for i in range(4)},
        **{"o"+str(i): "4"+str((i+1)%4)+str(i) for i in range(4)},
    }
    dual = face_dual(fs, {"0w":"02","2w":"02","1w":"13","3w":"13"})
    I,J,U,V = "i0","i2","o1","o3"
    carriers = {
        "01":I,"02":I,"13":I,"23":J,"12":U,"14":U,"24":U,"03":V,"04":V,"34":V
    }
    node_expected = {
        I: {"2":"13","3":"02","4":"01"},
        J: {"0":"13","1":"02","4":"23"},
        U: {"0":"14","3":"24"},
        V: {"1":"04","2":"34"},
    }
    routes_all = []
    for s, expected in node_expected.items():
        assert set(expected) == set("01234").difference(fs[s])
        for c in "01234":
            ps = shortest(dual,s,target(fs,c))
            assert len(ps)==1 and len(ps[0])<=2
            routes_all.append(ps[0])
            assert crossed(dual,ps[0]) == ([expected[c]] if c in expected else [])
            for f in crossed(dual,ps[0]):
                assert c not in f
                for carrier in (e for e,u in carriers.items() if u==s and c not in e):
                    a,b=carrier
                    d,e=sorted(set("01234").difference((a,b,c)))
                    assert f not in {edge(a,c),edge(b,c),edge(d,e)}

    mids = {edge(I,J):"i1",edge(I,U):"o0",edge(I,V):"o0",
            edge(J,U):"o2",edge(J,V):"o2",edge(U,V):"o0"}
    j3_transcribed = {
        ("02","23"): {"03","14"}, ("13","23"): {"12","04"},
        ("01","12"): {"02","34"}, ("02","12"): {"01","34"},
        ("12","13"): {"23","04"}, ("01","14"): {"04","23"},
        ("02","24"): {"04","13"}, ("13","14"): {"34","02"},
        ("12","23"): {"13","04"}, ("23","24"): {"34","01"},
        ("04","14"): {"01","23"}, ("14","34"): {"13","02"},
        ("04","24"): {"02","13"}, ("24","34"): {"23","01"},
    }
    reflection=str.maketrans("0123","1032")
    for es,lost in list(j3_transcribed.items()):
        s={carriers[e] for e in es}
        if U in s and V not in s:
            a,b=(edge(*e.translate(reflection)) for e in es)
            j3_transcribed[tuple(sorted((a,b)))]={edge(*e.translate(reflection)) for e in lost}
    j3_seen={}
    n_pairs=0
    for a,b in combinations(sorted(carriers),2):
        s,t=carriers[a],carriers[b]
        if s==t:
            continue
        mid=mids[edge(s,t)]
        if {s,t}=={I,U} and "12" in (a,b):
            mid="i1"
        if {s,t}=={I,V} and "03" in (a,b):
            mid="i3"
        p=(s,mid,t)
        ps=shortest(dual,s,[t])
        assert p in ps and len(p)==3
        routes_all.append(p)
        fs_cross=crossed(dual,p)
        assert len(set(fs_cross))==2
        n_pairs+=1
        if set(a)&set(b):
            ends=set(a)^set(b)
            remainder=set("01234").difference(set(a)|set(b))
            missing={edge(*ends),edge(*remainder)}
            assert set(fs_cross).isdisjoint(missing)
            j3_seen[a,b]=missing
    assert j3_seen==j3_transcribed
    # The only disconnected intersections are the two known split-cube sectors.
    splits=set()
    for p,q in combinations(routes_all,2):
        common=set(p)&set(q)
        if len(common)==2 and len(p)==len(q)==3 and p[1]!=q[1] and {p[0],p[-1]}=={q[0],q[-1]}:
            splits.add(frozenset(common))
        else:
            subtree_paths_intersect_in_chain([p,q])
    assert splits=={frozenset((I,U)),frozenset((I,V))}
    print(f"K5: J2 and {len(j3_seen)} adjacent-carrier J3 rows, {n_pairs} routed carrier pairs, and both split sectors verified.")


K33_1={"L":"0w1","M":"1w32","R":"3w4","N":"4w05","E":"2345","F":"5012"}
K33_2={"L":"0w1","M":"1w32","R":"3w4","O0":"012","O2":"234","O4":"4w0",
       "I0":"025","I2":"245","I4":"405"}
STAR={"0w":"03","3w":"03","1w":"14","4w":"14"}
CHORD={"02","24","04"}
A=set("024")
D=set("135")


def check_mode1() -> None:
    dual=face_dual(K33_1,STAR)
    prices=fixed_costs(dual,[edge("L","F"),edge("F","E")],[])
    routes_all=[]
    starts={"F","E","L"}
    mark_faces={"01":"F","12":"F","05":"F","23":"E","34":"E","45":"E",
                "25":"E","03":"L","14":"L"}
    node_starts={"0":"F","1":"F","2":"E","3":"E","4":"E","5":"F"}
    expected={
        "F":{"3":"25","4":"25"},"E":{"0":"25","1":"25"},
        "L":{"2":"01","5":"01","3":"14","4":"03"},
    }
    for f in starts:
        for j in "012345":
            p=chosen(shortest(dual,f,target(K33_1,j)),prices)
            routes_all.append(p)
            es=crossed(dual,p)
            assert es==([expected[f][j]] if j in expected[f] else [])
            assert all(j not in x for x in es)
            for s,i in (("M","3"),("N","4")):
                if s in p:
                    assert (f,j,p)==("L",i,("L",s))
    for f,g in combinations(starts,2):
        p=chosen(shortest(dual,f,[g]),prices)
        routes_all.append(p)
        es=crossed(dual,p)
        if len(es)==2:
            assert p in [("L","F","E"),("E","F","L")] and set(es)=={"01","25"}
        else:
            assert len(es)==1
    subtree_paths_intersect_in_chain(routes_all)
    for far,near,carrier in [("3","0","03"),("4","1","14")]:
        q=chosen(shortest(dual,mark_faces[carrier],target(K33_1,far)),prices)
        competitors=[e for e in mark_faces if far in e and near not in e]
        assert len(competitors)==2
        for e in competitors:
            p=chosen(shortest(dual,mark_faces[e],target(K33_1,near)),prices)
            assert set(p).isdisjoint(q)
        p=chosen(shortest(dual,node_starts[far],target(K33_1,near)),prices)
        assert set(p).isdisjoint(q)
    print("K3,3 mode I: J4/J5, isolated chord sectors, and both far E2/F2 route inputs verified.")


def admissible_node_paths_2(dual: Graph, s: str, j: str) -> List[FacePath]:
    # Remove only alternatives excluded by the manuscript's inequalities:
    # I0-I2 > every other secondary length added together;
    # ML and MR are both cheaper than every other edge.
    paths=shortest(dual,s,target(K33_2,j))
    expensive=edge("I0","I2")
    low={edge("L","M"),edge("M","R")}
    if any(expensive not in toggles(p) for p in paths):
        paths=[p for p in paths if expensive not in toggles(p)]
    if len(paths[0])==2 and any(toggles(p)<=low for p in paths):
        paths=[p for p in paths if toggles(p)<=low]
    return paths


def not_alternating(cycle: List[str], end_pair: Tuple[str,str]) -> bool:
    a,b=sorted(cycle.index(x) for x in end_pair)
    return (b-a)%4 != 2


def check_mode2() -> None:
    dual=face_dual(K33_2,STAR)
    prices=fixed_costs(dual,[edge("L","M"),edge("M","R")],[edge("I0","I2")])
    carriers={"01":"L","03":"L","12":"M","23":"M","14":"R","34":"R","05":"I0","25":"I0","45":"I2"}
    assert all(len(set(e)&A)==len(set(e)&D)==1 for e in carriers)
    assert {e for e in carriers if carriers[e]=="L"}=={"01","03"}
    assert {e for e in carriers if carriers[e]=="M"}=={"12","23"}
    assert {e for e in carriers if carriers[e]=="R"}=={"14","34"}
    assert {e for e in carriers if carriers[e]=="I0"}=={"05","25"}
    assert {e for e in carriers if carriers[e]=="I2"}=={"45"}
    intervals={"03":("0w","L"),"14":("4w","R")}
    assert all(loc[0][0] in e and loc[1]==carriers[e] and STAR[loc[0]]==e for e,loc in intervals.items())
    route_cases={
      "L":{"2":{("14","")},"3":{("14","")},"4":{("03","")},"5":{("01","02"),("03","04")}},
      "R":{"2":{("03","")},"1":{("03","")},"0":{("14","")},"5":{("34","24"),("14","04")}},
      "M":{"0":{("14","")},"4":{("03","")},"5":{("12","02"),("23","24")}},
      "I0":{"4":{("25",""),("05","")},"1":{("","02")},"3":{("12","02")}},
      "I2":{"0":{("25",""),("45","")},"3":{("","24")},"1":{("23","24")}},
    }
    total_routes=[]
    for s, by_node in route_cases.items():
        assert set(by_node)==set("012345").difference(K33_2[s])
        for j in "012345":
            for p in admissible_node_paths_2(dual,s,j):
                chord=[e for e in crossed(dual,p) if e in CHORD]
                old=[e for e in crossed(dual,p) if e not in CHORD]
                assert len(chord)<=1 and len(old)<=1 and all(j not in e for e in old)
                actual=((old or [""])[0],(chord or [""])[0])
                assert actual in by_node.get(j,{("","")}), (s,j,p,actual)
                for c in [c for c,f in carriers.items() if f==s]:
                    a,=set(c)&A
                    b,=set(c)&D
                    if chord:
                        assert j in D and j!=b and a in chord[0], (c,j,p)
            total_routes.append(chosen(shortest(dual,s,target(K33_2,j)),prices))
    starts=["L","R","M","I0","I2"]
    twocases={
        frozenset(("L","R")):{frozenset(("14","03"))},
        frozenset(("I0","R")):{frozenset(("25","34")),frozenset(("05","14")),frozenset(("12","03"))},
        frozenset(("I2","L")):{frozenset(("25","01")),frozenset(("45","03")),frozenset(("23","14"))},
    }
    seen=defaultdict(set)
    for s,t in combinations(starts,2):
        ps=shortest(dual,s,[t])
        total_routes.append(chosen(ps,prices))
        for p in ps:
            chord=[e for e in crossed(dual,p) if e in CHORD]
            old=[e for e in crossed(dual,p) if e not in CHORD]
            assert len(old)<=2 and len(set(old))==len(old)
            assert len(chord)==int((s[0]=="I")!=(t[0]=="I"))
            if len(old)==2:
                seen[frozenset((s,t))].add(frozenset(old))
            if chord:
                for c,x in carriers.items():
                    if x==s:
                        for e,y in carriers.items():
                            if y==t:
                                assert len((set(c)|set(e))&D)==2
                                assert set(chord[0])& (set(c)|set(e))&A, (c,e,p)
    assert seen==twocases
    subtree_paths_intersect_in_chain(total_routes)
    # Far diagonal E2/F2: all admitted routes for both mirrored instances.
    for far,near,src,other,side_near,other_carrier,far_carrier in [
        ("3","0","L","R","23","34","03"),
        ("1","4","R","L","12","01","14"),
    ]:
        q=admissible_node_paths_2(dual,src,far)
        assert q==[(src,"M")]
        assert carriers[far_carrier]==src and carriers[side_near]=="M"
        assert admissible_node_paths_2(dual,"M",near)==[("M",src)]
        assert admissible_node_paths_2(dual,other,near)==[(other,"O4")]
        assert carriers[other_carrier]==other
        assert all(p!=(other,"M") for p in admissible_node_paths_2(dual,other,far))
        for f in ("I0","I2","M",other):
            assert all(src not in p for p in admissible_node_paths_2(dual,f,far))
        assert not_alternating(["near","p","far","q"],("near","p"))
        assert not_alternating(["near","out","in","q"],("near","out"))
    print("K3,3 mode II: J6–J8, literal crossed-side endpoints, and far-port route inputs verified.")


def chord_witness(target_kind: str) -> Tuple[str,List[str],str]:
    # a=0, j=2, k=4; b=1, d=3, g=5; p and q are mark vertices.
    if target_kind=="node":
        return ("p24130", ["p1","p3","p0","21","23","20","41","43","450"], "p3")
    c=target_kind
    if c=="0":
        return ("q24130", ["qp1","q3","q0","21","23","20","41","43","450"], "pq")
    if c=="2":
        return ("p241q0", ["p1","pq","p0","21","2q","20","41","43q","450"], "pq")
    assert c=="4"
    return ("p241q0", ["p1","pq","p0","21","23q","20","41","4q","450"], "pq")


def check_chord() -> None:
    for kind in ("node","0","2","4"):
        old={edge(a,d) for a in A for d in D}
        old.remove("01")
        old.update(("0p","1p"))
        if kind!="node":
            old.remove(edge(kind,"3"))
            old.update((edge(kind,"q"),edge("3","q")))
        branch,path,P=chord_witness(kind)
        left,right=branch[:3],branch[3:]
        assert len(branch)==len(set(branch))==6 and len(path)==9
        seen_edges=set()
        seen_inside=set()
        for (u,v),p in zip(((u,v) for u in left for v in right),path):
            assert p[0]==u and p[-1]==v and len(p)==len(set(p))
            middle=set(p[1:-1])
            assert middle.isdisjoint(branch) and middle.isdisjoint(seen_inside)
            seen_inside|=middle
            es={edge(x,y) for x,y in zip(p,p[1:])}
            assert es.isdisjoint(seen_edges)
            seen_edges|=es
        assert seen_edges-old=={"02",edge(*P)}
    print("Four actual-chord K3,3 witnesses verified: full P, actual 02, no other external edge.")


def main() -> None:
    check_k5()
    check_mode1()
    check_mode2()
    check_chord()


if __name__=="__main__":
    main()
