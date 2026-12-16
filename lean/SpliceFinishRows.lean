import SpliceMove

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section

variable {V E : Type} {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) {p q kl kr : ℕ}

private theorem side_lift_touch {S : Finset E} (hS : S ⊆ Z.left∪Z.right)
    (hs : Touch G (Z.left∪Z.right) Z.s) (ht : Touch G (Z.left∪Z.right) Z.t)
    (v : SideV G S Z.s Z.t) : Touch G (Z.left∪Z.right) v.val := by
  rcases (touch_side_iff G S Z.s Z.t v.val).mp v.property with ⟨e,he,h⟩|h|h
  · exact ⟨e,hS he,h⟩
  · exact h.symm ▸ hs
  · exact h.symm ▸ ht

def sideLift {S : Finset E} (hS : S ⊆ Z.left∪Z.right)
    (hs : Touch G (Z.left∪Z.right) Z.s) (ht : Touch G (Z.left∪Z.right) Z.t) :
    SideV G S Z.s Z.t ↪ Vert G (Z.left∪Z.right) :=
  ⟨fun v => ⟨v.val,side_lift_touch Z hS hs ht v⟩,fun _ _ h => Subtype.ext (congrArg (fun x : Vert G (Z.left∪Z.right) => x.val) h)⟩

@[simp] theorem sideLift_val {S : Finset E} (hS : S ⊆ Z.left∪Z.right)
    (hs : Touch G (Z.left∪Z.right) Z.s) (ht : Touch G (Z.left∪Z.right) Z.t)
    (v : SideV G S Z.s Z.t) : (sideLift Z hS hs ht v).val = v.val := rfl

def fromBase {S : Finset E} (v : V) (h : Touch G S v) : SideV G S Z.s Z.t :=
  ⟨v,(touch_side_iff G S Z.s Z.t v).mpr (.inl h)⟩

def rowTogether
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr)
    (c : List (Option (Option (SumEdges Z)))) (v : Vert G (Z.left∪Z.right)) :
    List (Option (Option (SumEdges Z))) :=
  if v.val=Z.s then centerRow Z w L R else if v.val=Z.t then c else
    if h : Touch G Z.left v.val then L.row (fromBase Z v.val h)
    else R.row (fromBase Z v.val (((touch_union_iff G _ _ _).mp v.property).resolve_left h))

theorem render_incidence
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr)
    (c : List (Option (Option (SumEdges Z))))
    (hc : ∃ n, c.Perm (List.replicate n none ++ (L.b++R.b)))
    (v : Vert G (Z.left∪Z.right)) (e : SumEdges Z) :
    incidences e ((rowTogether Z w L R c v).map stripGuide) =
      endsCount (native G (Z.left∪Z.right)) v e := by
  rw [native_incidence]
  by_cases hs : v.val=Z.s
  · rw [rowTogether,ite_eq_left hs,hs]
    rw [stripGuide_incidence,centerRow,incidences_none,incidences_append,
      L.a_incidences,R.a_incidences,add_comm]
    exact incidence_split G Z Z.s e
  · by_cases ht : v.val=Z.t
    · rw [rowTogether,ite_eq_right hs,ite_eq_left ht,ht]
      exact splice_row Z Z.t L.b R.b c L.b_incidences R.b_incidences hc e
    · rw [rowTogether,ite_eq_right hs,ite_eq_right ht]
      split
      · rename_i hL
        rw [stripGuide_incidence,L.row_incidences]
        by_cases he : e.val ∈ Z.left
        · simp [he,fromBase]
        · rw [ite_eq_right he]
          symm
          apply incidence_indicator
          intro h
          have hr := (Finset.mem_union.mp e.property).resolve_left he
          exact (Z.common v.val hL ⟨e.val,hr,h⟩).elim hs ht
      · rename_i hL
        rw [stripGuide_incidence,R.row_incidences]
        by_cases he : e.val ∈ Z.right
        · simp [he,fromBase]
        · rw [ite_eq_right he]
          symm
          apply incidence_indicator
          intro h
          have hl := (Finset.mem_union.mp e.property).resolve_right he
          exact hL ⟨e.val,hl,h⟩

end
end Kuratowski.Rotation.Painted
