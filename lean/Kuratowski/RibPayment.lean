import Kuratowski.RibNative
import Kuratowski.RibItinerary

/-! Payment of a crossing with a genuine triangle side. A thread and
the side determine a subdivision with that exact exterior trace. -/
namespace Kuratowski.OnePart
open Classical FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F T : Finset E} {x y : V} {e : E}

namespace RibBook
private theorem oriented {D : Subdivision Kind.K33.graph G} {ij : Node × Node}
    (hG : G.Loopless) (he : e ∉ D.edges) (free : e ∉ T)
    (j : G.Joins e (D.branch ij.1) (D.branch ij.2))
    (i : Edge) (d : Fin 3) (hd : i.2 ≠ d) (hit : touches i.1 ij)
    (hx : (D.wire i).Interior x)
    (hy : D.branch (right d) = y ∨ ∃ u : Fin 3, (D.wire (u,d)).Interior y)
    (h : Link D x y T) : ∃ S, IsKuratowski G S ∧ S \ D.edges = insert e T := by
  obtain ⟨r, hr, hij⟩ := hit
  obtain ⟨p,hp₀,hp₁⟩ := perm2 (by decide : 2 ≤ 3) i.1 r hr
  obtain ⟨q,hq₀,hq₁⟩ := perm2 (by decide : 2 ≤ 3) i.2 d hd
  let A := Aut.six p q false
  let D' := A.on D
  have ha : G.Joins e (D'.branch (left 0)) (D'.branch (left 1)) := by
    change G.Joins e (D.branch (left (p 0))) (D.branch (left (p 1)))
    rw [show p 0 = i.1 from hp₀,show p 1 = r from hp₁]
    rcases hij with rfl|rfl
    · exact j
    · exact j.symm
  have hh : (D'.wire (0,0)).Interior x := by
    apply (A.interior D (0,0) x).mpr
    rwa [show A.e (0,0) = i from Prod.ext hp₀ hq₀]
  have ed : D'.edges = D.edges := A.edges D
  rw [← ed] at he ⊢
  rcases hy with rfl|⟨u,hu⟩
  · have eq : D'.branch (right 1) = D.branch (right d) := congrArg (D.branch ∘ right) hq₁
    exact normalized_node hG he free ha hh (by rw [eq]; exact h.rename A)
  · obtain ⟨v,rfl⟩ := p.surjective u
    refine normalized_mark hG he free ha v hh ((A.interior D _ _).mpr ?_) (h.rename A)
    rwa [show A.e (v,1) = (p v,d) from Prod.ext rfl hq₁]

theorem payment {D : Subdivision k.graph G}
    (hG : G.Loopless) (he : e ∉ D.edges) (free : e ∉ T)
    (M : Mode k) (s t : Site k) (b : M.Rib)
    (j : G.Joins e (D.branch (M.ribEnds b).1) (D.branch (M.ribEnds b).2))
    (hs : Lives D x s) (ht : Lives D y t) (h : Link D x y T)
    (hv : M.valid s t) (hit : M.ribCode b ∈ M.chords s t) :
    ∃ S, IsKuratowski G S ∧ S \ D.edges = insert e T := by
  cases k with
  | K5 => cases M; exact Fin.elim0 b
  | K33 =>
    rcases s with a|i <;> rcases t with c|l
    · rw [nodes_clear M a c hv] at hit
      cases hit
    · cases M <;> exact False.elim hv
    · obtain ⟨ha,d,hd,rfl⟩ := node_side M i c b hit
      exact oriented hG he free j i d hd ha hs (.inl ht) h
    · obtain ⟨hd,ha|ha⟩ := mark_side M i l b hit
      · exact oriented hG he free j i l.2 hd ha hs (.inr ⟨l.1,ht⟩) h
      · exact oriented hG he free j l i.2 (Ne.symm hd) ha ht (.inr ⟨i.1,hs⟩) h.symm

#print axioms Kuratowski.OnePart.RibBook.payment
end RibBook

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem chord_payment (r : P.Thread) (i : P.M.Rib) (e : F) (ha : P.rib i = some e)
    (h : P.M.ribCode i ∈ P.M.chords (P.fromSite r) (P.toSite r)) :
    ∃ S, IsKuratowski G S ∧ S \ P.D.edges = insert e.val (P.trace r) := by
  have hc := P.rib_chord ha
  have he : e.val ∉ P.trace r := fun he => P.off_chord _ (P.trace_zone r he) hc
  exact RibBook.payment P.simple.1 (chord_outside hc).1 he P.M _ _ i ((P.rib_iff i e).mp ha)
    (lives P.D (P.source r)) (lives P.D (P.target r)) (P.trace_link r) (P.valid r) h

#print axioms Kuratowski.OnePart.Plan.chord_payment
end Plan
end
end Kuratowski.OnePart
