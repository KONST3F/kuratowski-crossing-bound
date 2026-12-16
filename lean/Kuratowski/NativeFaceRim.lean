import Kuratowski.NativeSimpleFaces
import Kuratowski.SimpleRim

namespace Kuratowski.Rotation.FaceSimplicity
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
variable [DecidableEq (DType E)]

private theorem next_pair {A : Type} (f : List A) (hn : 2<f.length)
    (i : Fin f.length) :
    letI : NeZero f.length := ⟨by omega⟩
    (f[i],f[i+1])∈cycleArcs f := by
  let : NeZero f.length := ⟨by omega⟩
  let M : BoundaryCodes.Matching f.length := ⟨by omega,id,fun _ => rfl,by simp⟩
  have hh : M.advance i=i+1 := by
    apply Fin.ext
    have hc : (1 : Fin f.length).val = 1 := by
      change 1%f.length=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add,hc]
    by_cases h : i.val+1 < f.length
    · rw [M.advance_val_of_lt _ h,Nat.mod_eq_of_lt h]
    · have h' : i.val+1=f.length := by have hi := i.isLt; omega
      rw [M.advance_val_of_last _ h,h',Nat.mod_self]
  rw [← hh]
  exact advance_cycle_arc f M i

variable (D : DartRotation G (allEdges (E:=E))) (es : List (allEdges (E:=E)))
variable (hEs : es.Nodup) (hAll : ∀ e : allEdges (E:=E), e∈es)

include hEs hAll in
private theorem face_mate (d : DType E) : treeMate (ribbons es) d=flip d := by
  have hm := DartRotation.dartPair_mem d.1 es (hAll d.1)
  have he := DartRotation.ribbons_nodup_darts es hEs
  obtain ⟨e,b⟩ := d
  cases b
  · exact treeMate_of_chord he (Or.inl hm)
  · exact treeMate_of_chord he (Or.inr hm)

include hEs hAll in
private theorem face_needs_next (F : FaceBook (DType E))
    (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
    {f : List (DType E)} (hf : f∈F) (hn : 2<f.length) (i : Fin f.length) :
    letI : NeZero f.length := ⟨by omega⟩
    dartVertex G (flip f[i]) = dartVertex G f[i+1] := by
  let : NeZero f.length := ⟨by omega⟩
  have h : (f[i],f[i+1])∈faceArcs F := List.mem_flatMap.mpr ⟨f,hf,next_pair f hn i⟩
  have hm := hBook.mem_iff.mpr h
  rw [weave_is_treeMate] at hm
  obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hm
  change (treeMate (ribbons es) a,b)=(f[i],f[i+1]) at he
  rw [face_mate es hEs hAll] at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have ha : a=flip f[i] := by simpa only [flip_twice] using congrArg flip h₁
  obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp hab
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hA,hB⟩ := mem_cycleArcs hw'
  exact ((D.contents j _).mp (ha ▸ hA)).trans ((D.contents j _).mp (h₂ ▸ hB)).symm

omit [Fintype V] [Fintype E] [DecidableEq (DType E)] in
private theorem next_switch {F : Finset E} (d : Dart F) :
    G.Joins d.1.val (dartVertex G d) (dartVertex G (flip d)) := by
  obtain ⟨e,b⟩ := d
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

variable (F : FaceBook (DType E))
variable (hBook : (weave (ribbons es) (faceArcs D.initial)).Perm (faceArcs F))
variable {f : List (DType E)} (hf : f∈F) (hn : 2<f.length)
variable (hSimple : (f.map (dartVertex G ∘ flip)).Nodup)

include hEs hAll hSimple hf D hBook in
/-- Each face with at least three corners and simple physical head word is a
simple native rim with the exact original edge IDs. The edge after head i
is the dart at the next face position. -/
def face_rim :
    letI : NeZero f.length := ⟨by omega⟩
    SimpleRim.Rim G f.length := by
  letI : NeZero f.length := ⟨by omega⟩
  let head (i : Fin f.length) := dartVertex G (flip f[i])
  have hi : Function.Injective head := by
    intro a b hab
    have he : (f.map (dartVertex G ∘ flip))[a.val]'(by simp)=
        (f.map (dartVertex G ∘ flip))[b.val]'(by simp) := by
      simp only [List.getElem_map]
      exact hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hSimple).mp he)
  have heq : ∀ i : Fin f.length, G.Joins (f[i+1]).1.val (head i) (head (i+1)) := by
    intro i
    have e := next_switch (G:=G) f[i+1]
    change G.Joins (f[i+1]).1.val (dartVertex G f[i+1]) (head (i+1)) at e
    simpa only [← face_needs_next D es hEs hAll F hBook hf hn i] using e
  refine ⟨⟨head,hi⟩,⟨fun i => (f[i+1]).1.val,?_⟩,heq⟩
  intro i j h
  change (f[i+1]).1.val=(f[j+1]).1.val at h
  have hA := heq i
  have hB := heq j
  have hh : (head i=head j ∧ head (i+1)=head (j+1)) ∨
      (head i=head (j+1) ∧ head (i+1)=head j) := by
    rw [h] at hA
    rcases hA with hA|hA <;> rcases hB with hB|hB
    · exact Or.inl (Prod.mk.inj (hA.symm.trans hB))
    · exact Or.inr (Prod.mk.inj (hA.symm.trans hB))
    · exact Or.inr (and_comm.mp (Prod.mk.inj (hA.symm.trans hB)))
    · exact Or.inl (and_comm.mp (Prod.mk.inj (hA.symm.trans hB)))
  rcases hh with hh|hh
  · exact hi hh.1
  · have h1 := hi hh.1
    have h2 := hi hh.2
    have h3 : ((1 : Fin f.length)+1)=0 := by
      have hh : i+(1+1)=i := by rw [← add_assoc,h2,← h1]
      exact add_left_cancel (a:=i) (hh.trans (add_zero _).symm)
    have hval := congrArg Fin.val h3
    rw [Fin.val_add] at hval
    have hone : (1 : Fin f.length).val=1 := by
      change 1%f.length=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hone] at hval
    change 2%f.length=0 at hval
    rw [Nat.mod_eq_of_lt hn] at hval
    omega

include hEs hAll hSimple hf D hBook in
@[simp] theorem face_rim_ports :
    letI : NeZero f.length := ⟨by omega⟩
    (face_rim D es hEs hAll F hBook hf hn hSimple).ports = f.map (dartVertex G ∘ flip) := by
  let : NeZero f.length := ⟨by omega⟩
  unfold SimpleRim.Rim.ports
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

#print axioms face_rim
#print axioms face_rim_ports

end
end Kuratowski.Rotation.FaceSimplicity

