import SpliceDecorated

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section
variable {V E : Type}

theorem split_incidence {A : Type} (e : A) (u : List (Option A)) :
    incidences e u = 1 →
    ∃ a b, u = a ++ some e :: b ∧ incidences e (b++a) = 0 := by
  induction u with
  | nil => simp [incidences]
  | cons g u ih =>
    intro h
    by_cases q : g = some e
    · subst g
      refine ⟨[],u,rfl,?_⟩
      simp only [incidences,List.map_cons,List.sum_cons,ite_true] at h
      simp only [List.append_nil,incidences]
      omega
    · have h' : incidences e u = 1 := by
        simpa [incidences,q] using h
      obtain ⟨a,b,ha,hb⟩ := ih h'
      refine ⟨g::a,b,by simp [ha],?_⟩
      have hh : incidences e (g::a) = incidences e a := by
        simp [incidences,q]
      rw [incidences_append,hh,← incidences_append]
      exact hb

theorem incidence_zero_no_colour {A : Type} (e : A) (u : List (Option A))
    (h : incidences e u = 0) : some e ∉ u := by
  induction u with
  | nil => simp
  | cons g u ih =>
    intro hm
    rcases List.mem_cons.mp hm with he|hu
    · subst g
      simp [incidences] at h
    · have hz : incidences e u = 0 := by
        unfold incidences at *
        simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
        exact h.2
      exact ih hz hu

theorem real_head {A : Type}
    (rotate : ∀ (a b : List (Option A)) (P : Bag A), Real ((a++b)::P) → Real ((b++a)::P))
    (e : A) (u : List (Option A)) (P : Bag A) (h : Real (u::P))
    (he : incidences e u = 1) :
    ∃ v, Real ((some e::v)::P) ∧ u.Perm (some e::v) ∧ some e ∉ v := by
  obtain ⟨a,b,rfl,hb⟩ := split_incidence e u he
  refine ⟨b++a,?_,List.perm_middle.trans (List.perm_append_comm.cons _),incidence_zero_no_colour e _ hb⟩
  exact rotate a (some e::b) P h

def virtNative (S : Finset E) : ↥(Finset.univ : Finset (↥(augmented S))) :=
  ⟨virtualEdge S,Finset.mem_univ _⟩

theorem pole_incidence {G : Graph V E} (s t : V)
    (S : Finset E) (D : Decorated (native (G.addVirtual s t) (augmented S)) Finset.univ)
    (v : Vert (G.addVirtual s t) (augmented S)) :
    incidences (virtNative S) (normalRow D v) =
      (if s = v.val then 1 else 0) + (if t = v.val then 1 else 0) := by
  have K := normalRow_incidence D v (virtNative S)
  rw [native_incidence] at K
  exact K

end
end Kuratowski.Rotation.Painted
