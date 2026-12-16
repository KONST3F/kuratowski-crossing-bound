import ResumeGeometryReturns

/-! The two incidence tables partition the edge ends at each original
vertex of the marked core. In particular no terminal can double-count a
wire or a chord. -/
namespace Kuratowski.OnePart.Plan.Seating
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep PlanarizationSeed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k}
variable (n : P.M.Segment → ℕ) (A : P.Seating)

theorem house_old (v : On P.D) (d : P.edgeEnd n) :
    Sum.inl d ∈ A.house n v ↔ d ∈ P.socketsAt n v :=
  (A.posts n).turn.word_iff _ _

theorem house_new (v : On P.D) (s : P.MouthSlot) :
    Sum.inr (.inl s) ∈ A.house n v ↔ P.atSite s = v := by
  rw [house,A.lives n,A.apartment_mouth n,Equiv.apply_eq_iff_eq,Sum.inl.injEq]

theorem house_not_window (v : On P.D) (x : P.Curtains n) :
    Sum.inr (.inr x) ∉ A.house n v := by
  intro h
  have he := (A.lives n).mp h
  rw [A.apartment_window n] at he
  cases (P.beds n).injective he

variable (W : P.M.Window n → Option F)

theorem house_lit (v : On P.D) (e : F) :
    (∃ d ∈ A.house n v, P.letterInk n W d = some e) ↔ G.Incident e.val v.val := by
  constructor
  · rintro ⟨d|s|x,hd,he⟩
    · exact (P.socket_sound n ((A.house_old n v d).mp hd) he).2
    · exact ((P.slot_found v e).mp ⟨s,Option.some.inj he,(A.house_new n v s).mp hd⟩).2
    · exact (A.house_not_window n v x hd).elim
  · intro h
    by_cases hb : P.OnBase e
    · obtain ⟨d,hd,he⟩ := (P.socket_found n v e).mpr ⟨hb,h⟩
      exact ⟨.inl d,(A.house_old n v d).mpr hd,he⟩
    · obtain ⟨s,he,hs⟩ := (P.slot_found v e).mpr ⟨hb,h⟩
      exact ⟨.inr (.inl s),(A.house_new n v s).mpr hs,congrArg some he⟩

theorem house_unique (v : On P.D) {e : F} {d f : P.Letter n}
    (hd : d ∈ A.house n v) (he : P.letterInk n W d = some e)
    (hf : f ∈ A.house n v) (hg : P.letterInk n W f = some e) : d=f := by
  have off (s) (hs : P.letterInk n W (.inr (.inl s)) = some e) : ¬P.OnBase e := by
    obtain rfl := Option.some.inj hs
    exact (P.slot_lives s).1
  rcases d with d|s|x <;> rcases f with f|t|y
  · exact congrArg Sum.inl (P.socket_unique n ((A.house_old n v d).mp hd) he
      ((A.house_old n v f).mp hf) hg)
  · exact (off _ hg (P.socket_sound n ((A.house_old n v d).mp hd) he).1).elim
  · exact (A.house_not_window n v y hf).elim
  · exact (off _ he (P.socket_sound n ((A.house_old n v f).mp hf) hg).1).elim
  · have H := P.slot_unique (x:=s) (y:=t) (Option.some.inj (he.trans hg.symm))
      (((A.house_new n v s).mp hd).trans ((A.house_new n v t).mp hf).symm)
    rw [H]
  · exact (A.house_not_window n v y hf).elim
  all_goals exact (A.house_not_window n v x hd).elim

theorem house_hits (v : On P.D) (e : F) :
    TaggedVertices.hits F (P.letterInk n W) e (A.house n v) =
    (if (G.ends e.val).1 = v.val then 1 else 0) + (if (G.ends e.val).2 = v.val then 1 else 0) := by
  by_cases hi : G.Incident e.val v.val
  · obtain ⟨x,hx,he⟩ := (A.house_lit n W v e).mpr hi
    rw [one_hit (A.portfolio_clean n _) hx he (fun _ hy hg => A.house_unique n W v hy hg hx he)]
    have hl := P.simple.1 e.val
    unfold Graph.Incident at hi
    split_ifs with h g <;> first | rfl | exact (hl (h.trans g.symm)).elim | tauto
  · rw [none_hit (fun d hd he => hi ((A.house_lit n W v e).mp ⟨d,hd,he⟩))]
    obtain ⟨a,b⟩ := not_or.mp hi
    rw [ite_eq_right a,ite_eq_right b]

end
end Kuratowski.OnePart.Plan.Seating
#print axioms Kuratowski.OnePart.Plan.Seating.house_hits
