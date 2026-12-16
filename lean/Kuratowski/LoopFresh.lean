import Kuratowski.LoopTriangle
import Kuratowski.SewApart

/-! Reinsertion of any finite family of loops, retaining the exact
ordered list of crossing labels. The geometry is rebuilt only for
the newly inserted loops: the earlier placement remains unchanged. -/
namespace Kuratowski.PL.Loop
open Classical
noncomputable section
variable {V E : Type} [Fintype V] {G : Graph V E} {F : Finset E}

theorem insert_one (D : Drawing G F) (e : E) (he : e ∉ F)
    (hl : (G.ends e).1 = (G.ends e).2) :
    ∃ R : Drawing G (insert e F), R.certificate.events = D.certificate.events := by
  let c := D.curves.place (G.ends e).1
  obtain ⟨M,r,hr,hv,ha⟩ := fresh D.curves c
  let L := triangle c M r hr
  have heq (j : ↥({e} : Finset E)) : j.val = e := Finset.mem_singleton.mp j.property
  have same (j k : ↥({e} : Finset E)) : j = k := Subtype.ext ((heq j).trans (heq k).symm)
  let C : CurveSystem G {e} :=
    { place := D.curves.place
      arc := fun _ => L
      begin_at := fun j => by rw [heq j]; exact triangle_first c M r hr
      end_at := fun j => by rw [heq j,←hl]; exact triangle_last c M r hr
      avoid_vertices := fun _ v h => hv v (triangle_in h) }
  let T : Drawing G {e} :=
    { curves := C
      all_meetings_proper := fun i j h => (h (same i j)).elim
      no_triple := fun i j _ h => (h (same i j)).elim
      crossings := 0
      event := Fin.elim0
      no_duplicates := fun i => Fin.elim0 i
      all_recorded := fun i j h => (h (same i j)).elim }
  have H : Sew.Aligned D T :=
    { disjoint := Finset.disjoint_singleton_right.mpr he
      same := fun _ _ _ => rfl
      separate := fun _ _ eq => D.curves.place.injective eq
      left_clear := D.curves.avoid_vertices
      right_clear := C.avoid_vertices
      apart := by
        rintro i _ x ⟨t,_,_,rfl⟩ h
        change (triangle c M r hr).interiorContains _ at h
        exact ha i t (triangle_in h) }
  rw [← Finset.singleton_union,Finset.union_comm]
  refine ⟨H.join,H.events.trans ?_⟩
  have hnil : T.certificate.events = [] := by
    rfl
  rw [hnil,List.append_nil]

theorem insert_many (D : Drawing G F) (A : Finset E)
    (h : ∀ a ∈ A, (G.ends a).1 = (G.ends a).2) :
    ∃ R : Drawing G (A ∪ F), R.certificate.events = D.certificate.events := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.empty_union]; exact ⟨D,rfl⟩
  | @insert a A _ ih =>
    obtain ⟨R,hR⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.insert_union]
    by_cases ha : a ∈ A ∪ F
    · rw [Finset.insert_eq_of_mem ha]; exact ⟨R,hR⟩
    obtain ⟨T,hT⟩ := insert_one R a ha (h a (Finset.mem_insert_self _ _))
    exact ⟨T,hT.trans hR⟩

theorem restore (G : Graph V E) (F : Finset E)
    (D : Drawing G (F.filter fun e => (G.ends e).1 ≠ (G.ends e).2)) :
    ∃ R : Drawing G F, R.certificate.events = D.certificate.events := by
  let A := F.filter fun e => (G.ends e).1 = (G.ends e).2
  have ha (a : E) (ha : a ∈ A) := (Finset.mem_filter.mp ha).2
  have h := insert_many D A ha
  have heq : A ∪ (F.filter fun e => (G.ends e).1 ≠ (G.ends e).2) = F := by
    ext e
    by_cases he : (G.ends e).1 = (G.ends e).2 <;> simp [A,he]
  rw [heq] at h
  exact h

#print axioms insert_one
#print axioms restore
end
end Kuratowski.PL.Loop
