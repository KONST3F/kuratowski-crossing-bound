import ResumeGeometryDirectional
import Kuratowski.MarkedSpots

/-! A compressed side is partitioned into three monotone intervals:
marks, corridors, corner, with the first two swapped on its reverse.
The corner lies after the very last piece, not on the next side. -/
namespace Kuratowski.OnePart.Mode
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind}
variable (M : Mode k) (D : Subdivision k.graph G) (n : M.Segment → ℕ)

def phase (h : M.Half) (i : Fin (M.depth D n h.1.val + 1)) : ℕ :=
  if i.val < M.depth D n h.1.val then
    if i.val < (if h.2 then n h.1.val else M.span D h.1.val) then 0 else 1
  else 2

theorem phase_le (h : M.Half) (i) : M.phase D n h i ≤ 2 := by
  unfold phase; split_ifs <;> decide

theorem phase_lt (h : M.Half) {i j} (hl : M.phase D n h i < M.phase D n h j) :
    i < j := by
  by_contra hn
  change ¬i.val < j.val at hn
  unfold phase at hl
  split_ifs at hl <;> omega

theorem phase_mark (e : k.Edge) (i : Fin (M.count D e)) (b : Bool) :
    M.phase D n (M.half (.inl e) b) (stepNumber (i.castAdd (n (.inl e))) b) = b.toNat := by
  have hi := i.isLt
  cases b <;> simp only [phase,half,depth,span,stepNumber,Bool.false_eq_true,ite_true,ite_false,
    Fin.val_castSucc,Fin.val_castAdd,Fin.val_rev,Fin.val_succ,Bool.toNat_true,Bool.toNat_false] <;>
      split_ifs <;> omega

theorem phase_window (s : M.Segment) (i : Fin (n s)) (b : Bool) :
    M.phase D n (M.half s b) (stepNumber (i.natAdd (M.span D s)) b) = (!b).toNat := by
  have hi := i.isLt
  cases b <;> simp only [phase,half,depth,stepNumber,Bool.false_eq_true,ite_true,ite_false,
    Fin.val_castSucc,Fin.val_natAdd,Fin.val_rev,Fin.val_succ,Bool.not_false,Bool.not_true,
    Bool.toNat_true,Bool.toNat_false] <;> split_ifs <;> omega

def grade (r : ℕ) (h : M.Half) (i) :=
  3*(M.here r).idxOf h + M.phase D n h i

theorem separated {r : ℕ} {a b : M.Half} (ha : a ∈ M.here r) (hb : b ∈ M.here r) {i j}
    (lt : M.grade D n r a i < M.grade D n r b j) :
    [M.travel D n a i,M.travel D n b j].Sublist (M.leg D n r) := by
  unfold grade at lt
  have he := M.phase_le D n b j
  have le : (M.here r).idxOf a ≤ (M.here r).idxOf b := by omega
  rcases le.eq_or_lt with e|h
  · have eq := (List.idxOf_inj ha).mp e
    subst b
    exact (M.run_pair D n a (M.phase_lt D n a (by omega))).trans (M.rung D n ha)
  · have hs := (pair_of_addr hb h).flatMap (M.run D n)
    rw [List.flatMap_cons,List.flatMap_singleton] at hs
    have sa := List.singleton_sublist.mpr
      (show M.travel D n a i ∈ M.run D n a from List.mem_ofFn.mpr ⟨_,rfl⟩)
    have sb := List.singleton_sublist.mpr
      (show M.travel D n b j ∈ M.run D n b from List.mem_ofFn.mpr ⟨_,rfl⟩)
    exact (sa.append sb).trans hs

def arrivalCode (h : M.Half) := peakCode (dartVertex M.skeleton (opposite h))

theorem face_codes (r : ℕ) :
    (M.here r).map M.arrivalCode = ((M.chambers[r]?).getD []).rotate 1 := by
  have H := congrArg (fun L => (L[r]?).getD []) M.target_code
  rw [here]
  simp only [List.getElem?_map] at H
  cases ea : M.plates[r]? <;> cases eb : M.chambers[r]? <;>
    simp only [ea,eb,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none,List.map_nil,
      List.rotate_nil] at H ⊢ <;> exact H

theorem corners_clean : ∀ l ∈ M.plates, (l.map M.arrivalCode).Nodup := by
  cases M <;> decide +kernel

theorem corner_grade {r : ℕ} {h : M.Half} (hh : h ∈ M.here r) {v : k.Vertex}
    (hv : dartVertex M.skeleton (opposite h) = .inl v) :
    M.grade D n r h (Fin.last _) = M.spot r (.inl (.inl v)) := by
  have hu : (M.here r).map M.arrivalCode |>.Nodup := by
    unfold here at hh ⊢
    cases he : M.plates[r]? with
    | none => exact List.nodup_nil
    | some l => exact M.corners_clean _ (List.mem_of_getElem? he)
  have he : M.arrivalCode h = vertexCode k v := by rw [arrivalCode,hv]; rfl
  have hl : (M.here r).idxOf h < ((M.here r).map M.arrivalCode).length := by
    rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr hh
  have hj := hu.idxOf_getElem _ hl
  rw [List.getElem_map,List.getElem_idxOf,he] at hj
  rw [grade,spot,←M.face_codes,hj]
  simp [phase]

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.separated
#print axioms Kuratowski.OnePart.Mode.corner_grade
