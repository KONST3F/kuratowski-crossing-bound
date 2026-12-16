import Kuratowski.BaseK5
import Kuratowski.Polygon
import Kuratowski.ParallelStructural

namespace Kuratowski.PL.BaseK5
open Kuratowski.PL
noncomputable section

abbrev K5Edge := {p : Fin 5 × Fin 5 // p.1<p.2}
abbrev K5Vertex := Fin 5

private def e01 : K5Edge := ⟨(0,1),by decide⟩
def e02 : K5Edge := ⟨(0,2),by decide⟩
private def e03 : K5Edge := ⟨(0,3),by decide⟩
private def e04 : K5Edge := ⟨(0,4),by decide⟩
private def e12 : K5Edge := ⟨(1,2),by decide⟩
def e13 : K5Edge := ⟨(1,3),by decide⟩
private def e14 : K5Edge := ⟨(1,4),by decide⟩
private def e23 : K5Edge := ⟨(2,3),by decide⟩
def e24 : K5Edge := ⟨(2,4),by decide⟩
def e34 : K5Edge := ⟨(3,4),by decide⟩

private instance decEdges : DecidableEq K5Edge :=
  (inferInstance : DecidableEq {p : Fin 5 × Fin 5 // p.1<p.2})
private instance decVertices : DecidableEq K5Vertex :=
  (inferInstance : DecidableEq (Fin 5))

def locations : List QPt := [(-4,4),(4,4),(4,-4),(-4,-4),(0,8)]

def vertexPoint (i : K5Vertex) : QPt := locations[i.val]!

def wireSize (e : K5Edge) : ℕ := if e=e24 ∨ e=e34 then 3 else 1

theorem wireSize_pos (e : K5Edge) : 0<wireSize e := by
  unfold wireSize
  split <;> decide

def wirePoint (e : K5Edge) (i : ℕ) : QPt :=
  if i=0 then vertexPoint e.val.1
  else if e=e24 ∧ i=1 then (7,-4)
  else if e=e24 ∧ i=2 then (7,7)
  else if e=e34 ∧ i=1 then (-7,-4)
  else if e=e34 ∧ i=2 then (-7,7)
  else vertexPoint e.val.2

@[simp] theorem wirePoint_first (e : K5Edge) : wirePoint e 0=vertexPoint e.val.1 := by
  simp [wirePoint]

@[simp] theorem wirePoint_last (e : K5Edge) : wirePoint e (wireSize e)=vertexPoint e.val.2 := by
  have hn : e24≠e34 := by decide
  by_cases h : e=e24
  · subst e
    simp [wirePoint,wireSize]
  · by_cases h' : e=e34
    · subst e
      simp [wirePoint,wireSize,Ne.symm hn]
    · simp [wirePoint,wireSize,h,h']

def labels : List (K5Edge×ℕ) :=
  [(e01,0),(e02,0),(e03,0),(e04,0),(e12,0),(e13,0),(e14,0),(e23,0),
    (e24,0),(e24,1),(e24,2),(e34,0),(e34,1),(e34,2)]

def label (i : Fin 14) : K5Edge×ℕ := labels[i.val]'(by exact i.isLt)

def castPoint (p : QPt) : Plane := (p.1,p.2)

theorem castPoint_inj : Function.Injective castPoint := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (p.1:ℝ)=(q.1:ℝ) at h1
  change (p.2:ℝ)=(q.2:ℝ) at h2
  apply Prod.ext
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem vertexPoint_inj : Function.Injective vertexPoint := by
  have h : ∀ i j : K5Vertex, vertexPoint i=vertexPoint j → i=j := by decide +kernel
  intro i j hh
  exact h i j hh

def wirePlace (e : K5Edge) (i : ℕ) : Plane := castPoint (wirePoint e i)

def place : K5Vertex ↪ Plane :=
  ⟨fun i => castPoint (vertexPoint i),castPoint_inj.comp vertexPoint_inj⟩

def endpointQ (i : Fin 14) (b : Fin 2) : QPt := if b=0 then (segment i).1 else (segment i).2

def Location (e : K5Edge) (i : Fin (wireSize e)) (j : Fin 14) : Prop :=
  label j=(e,i.val) ∧ segment j=(wirePoint e i.val,wirePoint e (i.val+1))

instance (e : K5Edge) (i : Fin (wireSize e)) (j : Fin 14) : Decidable (Location e i j) := by
  unfold Location
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem location_exists : ∀ (e : K5Edge) (i : Fin (wireSize e)), ∃ j : Fin 14, Location e i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem wirePoints_inj : ∀ (e : K5Edge) (i j : Fin (wireSize e+1)), wirePoint e i.val=wirePoint e j.val → i=j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem vertexHit : ∀ (e : K5Edge) (i : Fin (wireSize e+1)) (v : K5Vertex),
    wirePoint e i.val=vertexPoint v →
      (i.val=0 ∧ v=e.val.1) ∨ (i.val=wireSize e ∧ v=e.val.2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem otherEnd : ∀ (e : K5Edge) (v : K5Vertex), ∃ (j : Fin 14) (b : Fin 2),
    (label j).1≠e ∧ endpointQ j b=vertexPoint v := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem commonEndpoints : ∀ (i j : Fin 14) (b c : Fin 2),
    (label i).1≠(label j).1 → endpointQ i b=endpointQ j c →
      ∃ v : K5Vertex, endpointQ i b=vertexPoint v := by
  decide +kernel

theorem real_location {e : K5Edge} {i : Fin (wireSize e)} {j : Fin 14} (h : Location e i j) :
    source j=wirePlace e i.val ∧ target j=wirePlace e (i.val+1) := by
  simp [source,target,wirePlace,h.2,castPoint]

theorem real_endpoint {i : Fin 14} {r : ℝ} (h : End r) :
    ∃ b : Fin 2, (b.val:ℝ)=r ∧ affine r (source i) (target i)=castPoint (endpointQ i b) := by
  rcases h with rfl|rfl
  · exact ⟨0,rfl,by simp [source,affine,endpointQ,castPoint]⟩
  · exact ⟨1,rfl,by simp [target,affine,endpointQ,castPoint]⟩

theorem geometric_pair_unordered {i j : Fin 14} (hij : i≠j) {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (h : affine r (source i) (target i)=affine s (source j) (target j)) :
    (End r ∧ End s) ∨ (Distinguished i j r s ∨ Distinguished j i s r) := by
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact (geometric_pair hlt hr hr' hs hs' h).imp id Or.inl
  · exact (geometric_pair hlt hs hs' hr hr' h.symm).imp And.symm Or.inr

end
end Kuratowski.PL.BaseK5

