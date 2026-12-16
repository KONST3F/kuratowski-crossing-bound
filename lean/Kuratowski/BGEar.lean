import Kuratowski.BGTripod

namespace Kuratowski.UnitRouting

universe u v
variable {V : Type u} {E : Type v}

namespace Walk
variable {N : Network V E} {s t : V}

theorem last_hit (w : Walk N s t) (P : V → Prop) (h : ∃ x∈w.vertices, P x) :
    ∃ x, ∃ p : Walk N x t, P x ∧ p.vertices.Sublist w.vertices ∧
      ∀ a∈p.vertices, a≠x → ¬P a := by
  classical
  induction w with
  | nil a =>
    obtain ⟨x,hx,hP⟩ := h
    have hh : x=a := by simpa [vertices] using hx
    subst x
    exact ⟨a,.nil _,hP,List.Sublist.refl _,by simp [vertices]⟩
  | cons e w ih =>
    by_cases h' : ∃ x∈w.vertices, P x
    · obtain ⟨x,p,hP,hsub,havoid⟩ := ih h'
      exact ⟨x,p,hP,List.Sublist.cons _ hsub,havoid⟩
    · obtain ⟨x,hx,hP⟩ := h
      rcases List.mem_cons.mp hx with hh | hh
      · subst x
        refine ⟨N.tail e,.cons e w,hP,List.Sublist.refl _,?_⟩
        intro a ha hne hPa
        exact h' ⟨a,(List.mem_cons.mp ha).resolve_left hne,hPa⟩
      · exact False.elim (h' ⟨x,hh,hP⟩)

end Walk

namespace Stage
open Split
variable [DecidableEq V]
variable (G : Graph V E)

structure AttachedEar (S B : Finset V) (u v : V) where
  left : V
  right : V
  left_branch : left∈B
  right_old : right∈S
  right_other : right∉B
  wire : G.Path left right
  interiors_fresh : ∀ a, wire.Interior a → a∉S
  avoids_left_end : ¬ Use G wire u
  avoids_right_end : ¬ Use G wire v

/-- An actual open ear from inside a subdivided branch to another old position. -/
theorem trimmed_attached_ear {S B : Finset V} {u v x y : V}
    (hx : x∈B) (hy : y∈S ∧ y∉B) (h : ConnectsWithout G {u,v} x y) :
    Nonempty (AttachedEar G S B u v) := by
  obtain ⟨w,hw⟩ := avoiding_walk G h
  obtain ⟨p,hsub,hpN⟩ := w.simple_subwalk
  obtain ⟨r,q,hR,hqsub,hqavoid⟩ :=
    p.first_hit (fun a => a∈S ∧ a∉B) ⟨y,p.end_mem,hy⟩
  obtain ⟨l,z,hL,hzsub,hzavoid⟩ := q.last_hit (fun a => a∈B) ⟨x,q.start_mem,hx⟩
  have hN := hzsub.nodup (hqsub.nodup hpN)
  have hne : l≠r := fun h => hR.2 (h ▸ hL)
  let ear := toGraphPath z hN hne
  have hm (a) : Use G ear a ↔ a∈z.vertices :=
    toGraphPath_vertex_mem z hN hne a
  refine ⟨⟨l,r,hL,hR.1,hR.2,ear,?_,?_,?_⟩⟩
  · intro a haInt haS
    obtain ⟨i,h₀,h₁,ha⟩ := haInt
    have hmz := (hm a).mp ⟨i,ha⟩
    have hneL : a≠l := fun h => h₀ (ear.vertex.injective (ha.trans (h.trans ear.first.symm)))
    have hneR : a≠r := fun h => h₁ (ear.vertex.injective (ha.trans (h.trans ear.last.symm)))
    have haB : a∉B := hzavoid a hmz hneL
    have hmq := hzsub.subset hmz
    rw [q.vertices_eq_initial,List.mem_append] at hmq
    rcases hmq with hh | hh
    · exact hqavoid a hh ⟨haS,haB⟩
    · exact hneR (List.mem_singleton.mp hh)
  · intro hh
    have hh' := hw u (hsub.subset (hqsub.subset (hzsub.subset ((hm u).mp hh))))
    exact hh' (by simp)
  · intro hh
    have hh' := hw v (hsub.subset (hqsub.subset (hzsub.subset ((hm v).mp hh))))
    exact hh' (by simp)

theorem ear_of_subdivided_branch {S B : Finset V} {u v x y : V}
    (hu : u∈B) (hv : v∈B) (hx : x∈B) (hxu : x≠u) (hxv : x≠v)
    (hy : y∈S ∧ y∉B)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    Nonempty (AttachedEar G S B u v) := by
  classical
  have hcard : ({u,v} : Finset V).card<3 := by
    by_cases h : u=v <;> simp [h]
  have hx' : x∉({u,v} : Finset V) := by simp [hxu,hxv]
  have hy' : y∉({u,v} : Finset V) := by
    simp [show y≠u from fun h => hy.2 (h.symm ▸ hu),
          show y≠v from fun h => hy.2 (h.symm ▸ hv)]
  exact trimmed_attached_ear G hx hy (hc _ hcard x y hx' hy')

#print axioms trimmed_attached_ear
#print axioms ear_of_subdivided_branch

end Stage
end Kuratowski.UnitRouting
