import Kuratowski.FrameFreeCoordinates

namespace Kuratowski.Graph
open scoped Classical
open UnitRouting UnitRouting.Split
noncomputable section
universe u e f
variable {U : Type u} {E : Type e} {F : Type f}

/-- A walk may replace each actual edge by any walk in the new graph
between the same vertices, in the same orientation. -/
theorem reached_transfer (G : Graph U E) (H : Graph U F)
    (h : ∀ e : E, (H.Reached (G.ends e).1 (G.ends e).2) ∧
                   (H.Reached (G.ends e).2 (G.ends e).1))
    {a b : U} (p : G.Reached a b) : H.Reached a b := by
  obtain ⟨p⟩ := p
  induction p with
  | nil u => exact H.reached_refl u
  | cons e _ ih =>
    apply H.reached_trans ?_ ih
    rcases e with ⟨e,b⟩
    cases b
    · exact (h e).1
    · exact (h e).2

end
end Kuratowski.Graph

namespace Kuratowski.LabelContraction.TreeData
open scoped Classical
noncomputable section
universe u e
variable {U : Type u} {E : Type e} [Fintype E] (G : Graph U E)

def connects (S : Finset E) : Prop :=
  ∀ a b, (G.restrictEdges (S : Set E)).Reached a b

private theorem connects_univ
    (hc : ∀ a b, a≠b → Nonempty (G.Path a b)) : connects G Finset.univ := by
  intro a b
  by_cases hn : a=b
  · subst b
    exact Graph.reached_refl _ _
  · obtain ⟨P⟩ := hc a b hn
    exact Graph.reached_of_path _ (P.restrictNative (fun _ _ => Finset.mem_univ _))

omit [Fintype E] in
theorem connects_erase_of_alternate {S : Finset E} (hc : connects G S) (e : E)
    (P : G.Path (G.ends e).1 (G.ends e).2) (hP : P.edges ⊆ S) (he : e∉P.edges) :
    connects G (S.erase e) := by
  intro a b
  let H := G.restrictEdges ((S.erase e : Finset E) : Set E)
  apply Graph.reached_transfer (G.restrictEdges (S : Set E)) H ?_ (hc a b)
  intro j
  by_cases hj : j.val=e
  · have hs : ∀ i∈P.edges, i∈((S.erase e : Finset E) : Set E) :=
      fun i hi => Finset.mem_erase.mpr ⟨fun h => he (h ▸ hi),hP hi⟩
    change H.Reached (G.ends j.val).1 (G.ends j.val).2 ∧
      H.Reached (G.ends j.val).2 (G.ends j.val).1
    rw [hj]
    exact ⟨H.reached_of_path (P.restrictNative hs),
      H.reached_of_path (P.restrictNative hs).reverse⟩
  · let k : ((S.erase e : Finset E) : Set E) := ⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩
    exact ⟨H.reached_step (e:=k) (Or.inl rfl),H.reached_step (e:=k) (Or.inr rfl)⟩

/-- A cardinal-minimal spanning subgraph is a native tree: deletion of
one edge with an alternate path preserves reachability. -/
def of_connected (hc : ∀ a b, a≠b → Nonempty (G.Path a b)) : TreeData G := by
  let ok (n : ℕ) := ∃ S : Finset E, S.card=n ∧ connects G S
  have hex : ∃ n, ok n := ⟨_,Finset.univ,rfl,connects_univ G hc⟩
  let S : Finset E := Classical.choose (Nat.find_spec hex)
  have hS : S.card=Nat.find hex ∧ connects G S := Classical.choose_spec (Nat.find_spec hex)
  refine ⟨S,?_,?_⟩
  · intro a b hn
    obtain ⟨P⟩ := Graph.reached_path _ (hS.2 a b) hn
    exact ⟨P.forgetEdges,P.forgetEdges_support⟩
  · intro e he P hP
    by_contra hn
    have hc' := connects_erase_of_alternate G hS.2 e P hP hn
    have hm := Nat.find_min' hex (show ok (S.erase e).card from ⟨_,rfl,hc'⟩)
    rw [← hS.1] at hm
    exact (Nat.not_lt_of_ge hm) (Finset.card_erase_lt_of_mem he)

end
end Kuratowski.LabelContraction.TreeData

#print axioms Kuratowski.Graph.reached_transfer
#print axioms Kuratowski.LabelContraction.TreeData.connects_erase_of_alternate
#print axioms Kuratowski.LabelContraction.TreeData.of_connected

