import RotationSpacers
import Mathlib.Data.List.Rotate

/-! Gluing two face cycles along opposed intervals of marked darts.
No embedding assumption is needed: the resulting face cycles are constructed
as the two intervening subpaths between successive marks. -/
namespace Kuratowski.Zero
open Rotation
variable {A B : Type}

theorem rotation_decompose {L R : List A} (h : L ~r R) :
    ∃ U V, L=U++V ∧ R=V++U := by
  obtain ⟨n,hn,he⟩ := List.isRotated_iff_mod.mp h
  exact ⟨L.take n,L.drop n,(List.take_append_drop _ _).symm,
    he.symm.trans (List.rotate_eq_drop_append_take hn)⟩

theorem rotatedArcs {L R : List A} (h : L ~r R) : (cycleArcs L).Perm (cycleArcs R) := by
  obtain ⟨U,V,rfl,rfl⟩ := rotation_decompose h
  exact cycleArcs_rotate _ _

theorem rotatedFlatMap {L R : List A} (h : L ~r R) (f : A → List B) :
    L.flatMap f ~r R.flatMap f := by
  obtain ⟨U,V,rfl,rfl⟩ := rotation_decompose h
  rw [List.flatMap_append,List.flatMap_append]
  exact List.isRotated_append

theorem rotatedFilter {L R : List A} (h : L ~r R) (p : A → Bool) :
    L.filter p ~r R.filter p := by
  obtain ⟨U,V,rfl,rfl⟩ := rotation_decompose h
  rw [List.filter_append,List.filter_append]
  exact List.isRotated_append

theorem filterRotationLift {L R : List A} {p : A → Bool} (h : L.filter p ~r R) :
    ∃ T, L ~r T ∧ T.filter p=R := by
  obtain ⟨U,V,hcut,rfl⟩ := rotation_decompose h
  obtain ⟨W,X,rfl,rfl,rfl⟩ := List.filter_eq_append_iff.mp hcut
  exact ⟨_,List.isRotated_append,List.filter_append _ _⟩

theorem filterAtFirst {L : List A} {a : A} {R : List A} {p : A → Bool}
    (h : L.filter p=a::R) :
    ∃ T, L ~r a::T ∧ T.filter p=R ∧ p a=true := by
  obtain ⟨W,X,rfl,hW,ha,hX⟩ := List.filter_eq_cons_iff.mp h
  have hw : W.filter p=[] := List.filter_eq_nil_iff.mpr hW
  exact ⟨X++W,by simpa only [List.cons_append] using
    (List.isRotated_append (l:=W) (l':=a::X)),by simp [hw,hX],ha⟩

def markedFlip (m : A→Bool) (t : A→A) (d : A) := if m d then t d else d

private theorem commPair (X Y Z W : List A) :
    ((X++Y)++(Z++W)).Perm ((X++W)++(Y++Z)) := by
  rw [List.append_assoc,List.append_assoc X W,← List.append_assoc Y]
  exact (List.perm_append_comm (l₁:=Y++Z) (l₂:=W)).append_left X

/-- Two paths with opposed corresponding internal slots form one face per
gap. The endpoint marks are considered once, not as additional gaps. -/
theorem pathBands (m : A→Bool) (t : A→A) (ht : Function.Involutive t)
    (a z : A) (L R : List A) (ha : m a=true) (hz : m (t z)=true)
    (hm : R.filter m=((L.filter m).map t).reverse) :
    ∃ F : FaceBook A,
      ((pathArcs a L z ++ pathArcs (t z) R (t a)).map (mapSource (markedFlip m t))).Perm
        (faceArcs F) ∧ F.length=(L.filter m).length+1 ∧ (∀ f∈F,f≠[]) := by
  generalize hs : L.filter m=S at hm ⊢
  induction S generalizing a L R with
  | nil =>
    have hL : ∀ d∈L,markedFlip m t d=d :=
      fun d hd => ite_eq_right (List.filter_eq_nil_iff.mp hs _ hd)
    have hR : ∀ d∈R,markedFlip m t d=d :=
      fun d hd => ite_eq_right (List.filter_eq_nil_iff.mp hm _ hd)
    refine ⟨[t a :: (L++z::R)],?_,rfl,by simp⟩
    rw [List.map_append,mapSource_pathArcs _ _ _ _ hL,mapSource_pathArcs _ _ _ _ hR]
    simp only [markedFlip,ha,hz,ite_true,ht z,faceArcs,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,cycleArcs,pathArcs_break]
    exact .refl _
  | cons p P ih =>
    obtain ⟨X,U,rfl,hX,hp,hU⟩ := List.filter_eq_cons_iff.mp hs
    have hR : R.reverse.filter m=t p::P.map t := by
      rw [List.filter_reverse,hm,List.reverse_reverse,List.map_cons]
    obtain ⟨Y,T,hR',hY,htp,hT⟩ := List.filter_eq_cons_iff.mp hR
    have hR'' : R=T.reverse++t p::Y.reverse := by
      simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.cons_append,List.nil_append] using congrArg List.reverse hR'
    subst R
    have hi : T.reverse.filter m=(P.map t).reverse := by rw [List.filter_reverse,hT]
    obtain ⟨F,hF,hN,hNE⟩ := ih p U T.reverse hp hU hi
    let B := t a :: (X++p::Y.reverse)
    have hC : ((pathArcs a X p ++ pathArcs (t p) Y.reverse (t a)).map
        (mapSource (markedFlip m t))) = cycleArcs B := by
      rw [List.map_append,mapSource_pathArcs _ _ _ _
        (fun d hd => show markedFlip m t d=d from ite_eq_right (hX d hd)),
        mapSource_pathArcs _ _ _ _ (fun d hd => show markedFlip m t d=d from
          ite_eq_right (hY d (List.mem_reverse.mp hd)))]
      simp only [markedFlip,ha,htp,ite_true,ht p,B,cycleArcs,pathArcs_break]
    refine ⟨B::F,?_,by simp [hN],?_⟩
    · rw [pathArcs_break,pathArcs_break]
      apply ((commPair _ _ _ _).map _).trans
      rw [List.map_append,hC]
      exact hF.append_left _
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · simp [B]
      · exact hNE f hf

theorem glueBands (m : A→Bool) (t : A→A) (ht : Function.Involutive t)
    (L R : List A) (hn : L.filter m≠[])
    (hm : R.filter m ~r ((L.filter m).map t).reverse) :
    ∃ F : FaceBook A,
      ((cycleArcs L ++ cycleArcs R).map (mapSource (markedFlip m t))).Perm
        (faceArcs F) ∧ F.length=(L.filter m).length ∧ (∀ f∈F,f≠[]) := by
  obtain ⟨a,S,hs⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨X,hLX,hX,ha⟩ := filterAtFirst hs
  rw [hs,List.map_cons,List.reverse_cons] at hm
  obtain ⟨R',hR',hslot⟩ := filterRotationLift (hm.trans (List.isRotated_concat _ _))
  obtain ⟨Y,hRY,hY,hta⟩ := filterAtFirst hslot
  have hmatch : Y.filter m=((X.filter m).map t).reverse := by rwa [hX]
  obtain ⟨F,hF,hN,hNE⟩ := pathBands m t ht a a X Y ha hta hmatch
  refine ⟨F,?_,by rw [hN,hX,hs,List.length_cons],hNE⟩
  exact (((rotatedArcs hLX).append (rotatedArcs (hR'.trans hRY))).map _).trans hF

#print axioms glueBands
end Kuratowski.Zero
