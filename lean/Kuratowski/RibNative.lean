import Kuratowski.RibBook
import Kuratowski.MarkedSixAll

/-! Expand the four words using an actual thread and an actual chord.
The proof keeps the full exterior edge set, including the identity of
the chord rather than only its projected side in the old diagram. -/
namespace Kuratowski.OnePart.RibBook
open Classical FiniteWitness FiniteWitness.Bank Six TwoPartWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V₀ E : Type} {G : Graph V₀ E} {D : Subdivision Kind.K33.graph G}
    {T : Finset E} {x y : V₀} {e : E}

private theorem wire_of_joins (hG : G.Loopless) (j : G.Joins e x y) :
    ∃ Q : G.Path x y, Q.edges = {e} ∧ ∀ z, ¬ Q.Interior z := by
  rcases j with h|h
  · rw [← show (G.ends e).1 = x from congrArg Prod.fst h,
      ← show (G.ends e).2 = y from congrArg Prod.snd h]
    exact ⟨_, G.oneEdge_edges e (hG e), G.oneEdge_noInterior e (hG e)⟩
  · rw [← show (G.ends e).2 = x from congrArg Prod.snd h,
      ← show (G.ends e).1 = y from congrArg Prod.fst h]
    let Q := G.oneEdge e (hG e)
    exact ⟨Q.reverse, Q.reverse_edges.trans (G.oneEdge_edges e (hG e)),
      fun z hz => G.oneEdge_noInterior e _ z ((Q.reverse_interior z).mp hz)⟩

private theorem realize {m l : ℕ} {C : Cut .K33 m l} (M : Marks D C)
    (a b : Address .K33 m) (hG : G.Loopless) (he : e ∉ D.edges) (free : e ∉ T)
    (j : G.Joins e (D.branch (left 0)) (D.branch (left 1)))
    (link : Link D (M.place a) (M.place b) T)
    (menu : Menu C (together (one a b) (side m)) 1) :
    ∃ S, IsKuratowski G S ∧ S \ D.edges = insert e T := by
  obtain ⟨P,rfl,apart,out⟩ := link
  have po : ∀ z, P.Interior z → ¬ OldVertex D z :=
    fun z hz ⟨i,k,h⟩ => out z hz i k h
  obtain ⟨Q,hq,hn⟩ := wire_of_joins hG j
  have qo : ∀ z, Q.Interior z → ¬ OldVertex D z := fun z hz => (hn z hz).elim
  have qa : Disjoint D.edges Q.edges := by rwa [hq,Finset.disjoint_singleton_right]
  let A := Placement.single (M:=M) (a:=a) (b:=b) P po apart
  let B := Placement.single (M:=M) (a:=.inl (left 0)) (b:=.inl (left 1)) Q qo qa
  have ta : A.trace = P.edges := Placement.single_trace P po apart
  have tb : B.trace = {e} := (Placement.single_trace (M:=M) (a:=.inl (left 0))
    (b:=.inl (left 1)) Q qo qa).trans hq
  have ha : A.Apart B := by
    refine ⟨fun i => Fin.elim0 i,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun _ _ z _ => hn z,?_⟩
    rwa [ta,tb,Finset.disjoint_singleton_right]
  obtain ⟨f,_,hf⟩ := A.native_pair B ha menu
  refine ⟨f 0, (hf 0).1, ?_⟩
  rw [(hf 0).2,ta,tb,Finset.union_singleton]

theorem normalized_node (hG : G.Loopless) (he : e ∉ D.edges) (free : e ∉ T)
    (j : G.Joins e (D.branch (left 0)) (D.branch (left 1)))
    (hx : (D.wire (0,0)).Interior x) (h : Link D x (D.branch (right 1)) T) :
    ∃ S, IsKuratowski G S ∧ S \ D.edges = insert e T := by
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  let M : Marks D old10 :=
    ⟨fun _ => i.val,fun _ => h₀,fun a => by
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      exact h₁,fun a b _ hu => (lt_irrefl _ ((Subsingleton.elim a b) ▸ hu)).elim⟩
  exact realize M (.inr 0) (.inl (right 1)) hG he free j h node_menu

theorem normalized_mark (hG : G.Loopless) (he : e ∉ D.edges) (free : e ∉ T)
    (j : G.Joins e (D.branch (left 0)) (D.branch (left 1))) (u : Fin 3)
    (hx : (D.wire (0,0)).Interior x) (hy : (D.wire (u,1)).Interior y)
    (h : Link D x y T) : ∃ S, IsKuratowski G S ∧ S \ D.edges = insert e T := by
  rw [← carrier₀ u] at hx
  rw [← carrier₁ u] at hy
  obtain ⟨i,h₀,h₁,rfl⟩ := interior_index hx
  obtain ⟨k,g₀,g₁,rfl⟩ := interior_index hy
  let M : Marks D (old u) := {
    pos := fun a => if a = 0 then i.val else k.val
    positive := fun _ => by split <;> assumption
    below := by
      intro a
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
      · exact h₁
      · exact g₁
    ordered := by
      intro a b hab hl
      have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      rw [ha,hb,carrier₀,carrier₁] at hab
      exact (show (0:Fin 3) ≠ 1 by decide) (congrArg Prod.snd hab) |>.elim
  }
  exact realize M (.inr 0) (.inr 1) hG he free j h (mark_menu u)

#print axioms normalized_node
#print axioms normalized_mark
end
end Kuratowski.OnePart.RibBook
