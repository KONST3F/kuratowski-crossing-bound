import Kuratowski.LoopFresh
import Kuratowski.SupportDrawing
import Kuratowski.ParallelStructural

/-! Loopless bounds suffice without any prior assumption on the full edge
type. First pass to the graph on the incident vertices and actual nonloop
edge names. Restore isolated vertices and then the loops geometrically. -/
namespace Kuratowski.PL.Loop
open Classical SupportCuts
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {F : Finset E}

def active (G : Graph V E) (F : Finset E) :=
  F.filter fun e => (G.ends e).1 ≠ (G.ends e).2

omit [Fintype V] [Fintype E] in
theorem loopless (G : Graph V E) (F : Finset E) : (native G (active G F)).Loopless := by
  intro e h
  exact (Finset.mem_filter.mp e.property).2 (congrArg Subtype.val h)

theorem weighted (G : Graph V E) (F : Finset E)
    (h : WeightedBound (native G (active G F)) Finset.univ) : WeightedBound G F := by
  intro w hw
  obtain ⟨D,hD⟩ := native_bound G (active G F) h w
    (fun e he => hw e (Finset.mem_filter.mp he).1)
  obtain ⟨R,hR⟩ := restore G F D
  refine ⟨R,?_⟩
  have hc : R.certificate.cost w = D.certificate.cost w := by
    simp only [WeightedCrossing.Certificate.cost,hR]
    rfl
  exact hc.trans_le (hD.trans_eq (weightedCount_without_loops G F w))

theorem transfer
    (h : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.Loopless → WeightedBound G Finset.univ)
    (G : Graph V E) (F : Finset E) : WeightedBound G F :=
  weighted G F (h _ (loopless G F))

theorem unit_transfer
    (h : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.Loopless →
      ∃ D : Drawing G Finset.univ, D.crossings ≤ (kuratowskiSets G Finset.univ).card)
    (G : Graph V E) (F : Finset E) :
    ∃ D : Drawing G F, D.crossings ≤ (kuratowskiSets G F).card := by
  obtain ⟨A,hA⟩ := h _ (loopless G F)
  obtain ⟨D,hD,_⟩ := ambient_drawing A
  obtain ⟨R,hR⟩ := restore G F D
  have hc : R.certificate.cost (fun _ => 1) = D.certificate.cost (fun _ => 1) := by
    simp only [WeightedCrossing.Certificate.cost,hR]
    rfl
  rw [Drawing.cost_one,Drawing.cost_one] at hc
  have hw := native_mass_le G (active G F) (fun _ => 1)
  rw [weightedCount_one,weightedCount_one] at hw
  have he : kuratowskiSets G (active G F) = kuratowskiSets G F :=
    kuratowskiSets_without_loops _ _
  rw [he] at hw
  exact ⟨R,(hc.trans hD).trans_le (hA.trans hw)⟩

#print axioms transfer
#print axioms unit_transfer
end
end Kuratowski.PL.Loop
