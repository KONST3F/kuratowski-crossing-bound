import ResumeGeometrySeed

/-! Exact identification of the old-joint bill, on the full grafted
alphabet, with the carrier and chord account. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation Sweep PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}

theorem toll4 {α β : Type} (φ : α → β) (wt : β → ℕ) {u : List α} {a b : β}
    (h : u.map φ = [a,b,a,b]) : toll φ wt u = wt a * wt b := by
  rcases u with _|⟨x,_|⟨y,l⟩⟩ <;> simp only [List.map_nil,List.map_cons,List.cons.injEq,reduceCtorEq] at h
  · exact h.2.elim
  exact congrArg₂ (fun i j => wt i * wt j) h.1 h.2.1

theorem toll_after {α J S : Type} [DecidableEq α] (Q : P.Ground J α S) (wt : Option F → ℕ)
    (u : List α) : toll (Q.allColour P) wt (u.map Sum.inl) = toll Q.colour wt u := by
  rcases u with _|⟨x,_|⟨y,l⟩⟩ <;> rfl

namespace Seating
variable (A : P.Seating)

theorem exact_old (st : P.Lanes) (w : E → ℕ) (j : P.Joint P.Widths) :
    toll (P.letterInk P.Widths (P.windowPaint st)) (Pieces.ticket F w) (A.joint P.Widths j) =
    P.jointFee st w j := by
  rcases j with ⟨⟩|j
  · exact toll4 _ _ (A.centre_tenants P.Widths (P.windowPaint st))
  · exact toll4 _ _ (A.window_tenants P.Widths (P.windowPaint st) j)

theorem old_bill (hs : A.seats=P.chairs) (st : P.Lanes) (w : E → ℕ) :
    let M := A.mounted hs st
    fee (M.Q.allColour P) (Pieces.ticket F w) (M.Q.allJoints P) = ∑ j, P.jointFee st w j := by
  let M := A.mounted hs st
  change fee (M.Q.allColour P) _ (M.Q.allJoints P) = _
  rw [fee,Ground.allJoints,List.map_map]
  have h : (fun j => toll (M.Q.allColour P) (Pieces.ticket F w) ((M.Q.joints j).map Sum.inl)) =
      P.jointFee st w := by
    funext j
    rw [toll_after M.Q]
    exact A.exact_old st w j
  change (M.Q.records.map (fun j => toll (M.Q.allColour P) _ ((M.Q.joints j).map Sum.inl))).sum = _
  rw [h]
  exact Finset.sum_map_toList _ _

theorem base_fee [Fintype E] (hs : A.seats=P.chairs) (st : P.Lanes) (w : E → ℕ) :
    let M := A.mounted hs st
    fee (M.Q.allColour P) (Pieces.ticket F w) (M.Q.allJoints P) ≤ P.fixedCost w :=
  (A.old_bill hs st w).trans_le (P.joint_budget st w)

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.base_fee
