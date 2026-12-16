import ResumeGeometryTile

/-! Terminating chamber synthesis from local sector data. The sum of
the number of remaining chords and the number of ordered alternating
pairs decreases strictly at every move. The output has its actual
Euler identity and successor permutation, not just a count of meetings. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α I K Z : Type} [DecidableEq α]

namespace Stock
variable {S : Stock α I K Z} {T : Board α I}

theorem tile_exists (h : S.Ready T) {P : T.Pivot} (A : Board.Frame P) (j : I)
    (hj : P.next = (j,false)) (hc : T.clashes P.lead j) : Nonempty (Board.Tile A S) := by
  have hn : (A.C.word ++ S.tile P.lead j).Nodup := by
    rw [A.word]
    apply List.nodup_append.mpr
    refine ⟨T.clean,S.tile_nodup _ _,?_⟩
    rintro a ha b hb rfl
    exact h.available _ _ hc a ha (S.tile_loc hb).symm
  exact ⟨⟨⟨j,hj,S.fresh (P.lead,j,0),S.fresh (P.lead,j,1),
    S.fresh (P.lead,j,2),S.fresh (P.lead,j,3),hn⟩,rfl⟩⟩

theorem progress (h : S.Ready T) (ha : T.active.Nonempty) :
    ∃ B : S.Passage T, S.Ready B.next ∧ B.next.fuel < T.fuel := by
  obtain ⟨P⟩ := T.pivot ha
  obtain ⟨C,hw,hx,hy⟩ := P.cut
  let A : Board.Frame P := ⟨C,hw,hx,hy⟩
  rcases P.options with he|⟨j,hj,h1,h2,h3⟩
  · exact ⟨A.closePass he h,A.ready_close he h,A.close_smaller he⟩
  · have hm := P.next_mem
    rw [hj] at hm
    have hc : T.clashes P.lead j := by
      refine ⟨P.member,hm,?_⟩
      unfold RouteCatalogue.alternate RouteCatalogue.inside
      omega
    obtain ⟨B⟩ := tile_exists h A j hj hc
    exact ⟨B.pass h,B.ready h,B.t.smaller⟩

theorem finish (h : S.Ready T) : Nonempty (S.Finished T) := by
  suffices H : ∀ n : ℕ, ∀ U : Board α I, U.fuel = n → S.Ready U → Nonempty (S.Finished U) from
    H T.fuel T rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U he hu
    by_cases ha : U.active.Nonempty
    · obtain ⟨B,hb,hf⟩ := progress hu ha
      obtain ⟨R⟩ := ih B.next.fuel (hf.trans_eq he) B.next rfl hb
      exact ⟨B.finish R hu⟩
    · exact ⟨S.empty ha⟩

def compile (h : S.Ready T) : S.Finished T := Classical.choice (finish h)

namespace Finished
variable (B : S.Finished T)

theorem clean_work : B.chamber.work.Nodup := by
  rw [Chamber.work,B.boundary]
  exact B.clean

theorem clean_faces : B.chamber.faces.flatten.Nodup :=
  B.chamber.faces_used.nodup_iff.mp B.clean_work

theorem inner_words : ∀ u ∈ B.chamber.interior, u ≠ [] := by
  intro u hu
  obtain ⟨i,j,_,rfl⟩ := B.recorded u hu
  exact List.cons_ne_nil _ _

theorem degree_four : ∀ u ∈ B.chamber.interior, u.length = 4 := by
  intro u hu
  obtain ⟨i,j,_,rfl⟩ := B.recorded u hu
  rfl

theorem alternating : ∀ u ∈ B.chamber.interior, ∃ i j, T.clashes i j ∧
    u.map S.colour = [S.ink i,S.ink j,S.ink i,S.ink j] := by
  intro u hu
  obtain ⟨i,j,hc,rfl⟩ := B.recorded u hu
  exact ⟨i,j,hc,S.tile_tint i j⟩

theorem inner_present (x : α) (hx : x ∈ B.chamber.interior.flatten) :
    x ∈ pairedDarts B.chamber.edges := (B.ends x).mpr (.inr hx)

theorem boundary_present (x : α) (hx : x ∈ T.word) :
    x ∈ pairedDarts B.chamber.edges ↔ T.used x := by
  have hn : x ∉ B.chamber.interior.flatten := fun h =>
    (List.nodup_append.mp B.clean).2.2 x hx x h rfl
  rw [B.ends,or_iff_left hn]

end Finished
end Stock
end
end Kuratowski.Rotation.Sweep

#print axioms Kuratowski.Rotation.Sweep.Stock.finish
#print axioms Kuratowski.Rotation.Sweep.Stock.Finished.alternating
