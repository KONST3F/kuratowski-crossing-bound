import Kuratowski.LanePath

/-! The minimum is attained for the original face words. One simultaneous
ordering of the padded lanes works for every pair of threads. -/
namespace Kuratowski.OnePart
open Classical CorridorOrder RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Lanes

theorem cost_one (a b c d : ℕ) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    crossingCost (a,b) (c,d) = 1 ↔ alternate a b c d := by
  simp only [crossingCost,orderedChord]
  unfold alternate inside directAlt
  split <;> omega

theorem split_ends {p q : List ℕ} {a b e : ℕ}
    (h : unorderedRoutes p q [0,a,e] [0,b,e] = true) (hne : a ≠ b)
    {r : ℕ} (hp : r ∈ p) (hq : r ∈ q) : r = 0 ∨ r = e := by
  simp only [unorderedRoutes,undirected,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at h
  rcases h with ⟨h|h,h'|h'⟩|⟨h|h,h'|h'⟩ <;> subst_vars <;>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp hq <;> omega

end Lanes

namespace Plan.Address
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable {α : Type} [DecidableEq α] (A : P.Address α)

theorem read_lookup {r : Fin 9} {t : P.Thread} (ht : r.val ∈ P.route t) :
    lookupPiece (P.threadEquiv t) (A.board.room r) = some (A.piece r.val t) :=
  lookupPiece_unique _ (A.board.threadUnique _) _ (A.active r t ht)

theorem hit (st : P.Lanes) {r : Fin 9} {t u : P.Thread} (hne : t ≠ u)
    (h : A.Alt st r.val t u) :
    roomPairMeet A.mouth st (P.threadEquiv t) (P.threadEquiv u) (A.board.room r) = 1 := by
  obtain ⟨ht,hu,ha⟩ := h
  have ne (b c : Bool) : A.slot st r.val t b ≠ A.slot st r.val u c :=
    fun h => hne (A.slot_injective st ht hu h).1
  unfold roomPairMeet
  rw [A.read_lookup ht,A.read_lookup hu]
  change crossingCost ((A.piece r.val t).draw A.mouth st)
    ((A.piece r.val u).draw A.mouth st) = 1
  rw [A.drawn st ht,A.drawn st hu]
  exact (cost_one _ _ _ _ (ne _ _) (ne _ _) (ne _ _) (ne _ _)).mpr ha

theorem minimum (hc : A.SplitClear) : ∃ st, A.Good st := by
  obtain ⟨st,_,hno⟩ := board_minimizer_forbids_shared_chain A.board A.mouth A.injective
  refine ⟨st,?_⟩
  intro t u htu r s hr hs
  rcases P.common t u with h | h | h
  · by_contra hne
    obtain ⟨n,H,i,j,hi,hj⟩ := P.path_of_common h (mem_shared.mpr ⟨hr.1,hr.2.1⟩)
      (mem_shared.mpr ⟨hs.1,hs.2.1⟩) hne
    subst r s
    exact H.chain.no_two_crossing_rooms A.board A.mouth st hno
      (P.threadEquiv t) (P.threadEquiv u) (fun h => htu (P.threadEquiv.injective h))
      (H.both A) i j (fun h => hne (congrArg (fun x => (H.room x).val) h))
      (A.hit st htu hr) (A.hit st htu hs)
  · have zero (r : ℕ) (hr : A.Alt st r t u) : r = 0 :=
      (split_ends h (by decide) hr.1 hr.2.1).resolve_right (fun e => (hc st t u htu).1 h (e ▸ hr))
    exact (zero r hr).trans (zero s hs).symm
  · have zero (r : ℕ) (hr : A.Alt st r t u) : r = 0 :=
      (split_ends h (by decide) hr.1 hr.2.1).resolve_right (fun e => (hc st t u htu).2 h (e ▸ hr))
    exact (zero r hr).trans (zero s hs).symm

#print axioms minimum
end Plan.Address
end
end Kuratowski.OnePart
