import Kuratowski.ParallelStructural
import Kuratowski.Relabel
import Kuratowski.Bundles

/-! Exact witness mass under merging parallel edge identities, with an
explicit endpoint-sorted concrete collapse. -/
namespace Kuratowski
open Classical
open scoped BigOperators
noncomputable section
universe u v w
variable {V : Type u} {E : Type v} {F : Type w}

namespace ParallelCollapse
variable {G : Graph V E} {H : Graph V F} (π : E→F)
variable (pres : ∀ e : E, H.Joins (π e) (G.ends e).1 (G.ends e).2)
include pres

theorem same_projection_parallel {e f : E} (h : π e=π f) : G.Parallel e f := by
  have he := pres e
  rw [h] at he
  rcases he.unique_pair (pres f) with hs|hs
  · exact Or.inl (Prod.ext hs.1 hs.2)
  · exact Or.inr (Prod.ext hs.1 hs.2)

theorem injective_on_occurrence {S : Finset E} (hS : IsKuratowski G S) :
    Set.InjOn π S :=
  fun _ he _ hf h => isKuratowski_parallel_unique hS he hf (same_projection_parallel π pres h)

theorem push_occurrence {S : Finset E} (hS : IsKuratowski G S) :
    IsKuratowski H (S.image π) := by
  let R : Relabel G H S :=
    ⟨⟨fun a => π a.val,fun a b h => Subtype.ext (injective_on_occurrence π pres hS a.property b.property h)⟩,
      fun a => pres a.val⟩
  have he : R.outputSupport=S.image π := by
    ext x
    rw [R.mem_outputSupport,Finset.mem_image]
    exact ⟨fun ⟨a,h⟩=>⟨a.val,a.property,h⟩,fun ⟨a,h,ha⟩=>⟨⟨a,h⟩,ha⟩⟩
  rw [← he]
  exact Relabel.onOccurrence hS R

theorem pull_occurrence {A : Finset E} {S : Finset F} {p : ∀ x∈S,E}
    (hS : IsKuratowski H S) (hp : p∈S.pi (Bundles.fiber π A)) :
    IsKuratowski G (Bundles.chooseSupport S p) := by
  let R : Relabel H G S :=
    ⟨⟨fun a => p a.val a.property,Bundles.choose_inj π hp⟩,fun a => by
      have hh := Bundles.selected π hp a.val a.property
      have he := pres (p a.val a.property)
      rw [hh.2] at he
      rcases he with he|he
      · exact Or.inl (Prod.ext (congrArg Prod.fst he).symm (congrArg Prod.snd he).symm)
      · exact Or.inr (Prod.ext (congrArg Prod.snd he).symm (congrArg Prod.fst he).symm)⟩
  have he : R.outputSupport=Bundles.chooseSupport S p := by
    ext e
    rw [R.mem_outputSupport,Bundles.mem_chooseSupport]
    rfl
  rw [← he]
  exact Relabel.onOccurrence hS R

theorem occurrence_fibers [Fintype E] [Fintype F] (A : Finset E) :
    kuratowskiSets G A =
      (kuratowskiSets H (A.image π)).biUnion (Bundles.expand π A) := by
  ext T
  constructor
  · intro h
    obtain ⟨ht,hT⟩ := (mem_kuratowskiSets _ _ _).mp h
    apply Finset.mem_biUnion.mpr
    exact ⟨T.image π,(mem_kuratowskiSets _ _ _).mpr ⟨Finset.image_subset_image ht,
      push_occurrence π pres hT⟩,Bundles.mem_expand_of_inj ht (injective_on_occurrence π pres hT)⟩
  · intro h
    obtain ⟨S,hS,hT⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
    exact (mem_kuratowskiSets _ _ _).mpr ⟨Bundles.choose_subset π hp,
      pull_occurrence π pres ((mem_kuratowskiSets _ _ _).mp hS).2 hp⟩

theorem weightedCount_collapse [Fintype E] [Fintype F] (A : Finset E) (w : E→ℕ) :
    weightedCount G w A=weightedCount H (Bundles.weight π A w) (A.image π) := by
  have disjointFamilies : (kuratowskiSets H (A.image π) : Set (Finset F)).PairwiseDisjoint
      (Bundles.expand π A) := by
    intro S hS T hT hn
    apply Finset.disjoint_left.mpr
    intro U hU hU'
    exact hn ((Bundles.expand_image hU).symm.trans (Bundles.expand_image hU'))
  rw [weightedCount,weightedCount,occurrence_fibers π pres A,Finset.sum_biUnion disjointFamilies]
  exact Finset.sum_congr rfl (fun S _ => Bundles.expand_sum π A S w)

end ParallelCollapse

namespace Graph

def orderedEnds [LinearOrder V] (G : Graph V E) (e : E) : V×V :=
  let p := G.ends e
  if p.1≤p.2 then p else (p.2,p.1)

def pairGraph (V : Type u) : Graph V (V×V) := ⟨id⟩

theorem orderedEnds_joins [LinearOrder V] (G : Graph V E) (e : E) :
    (pairGraph V).Joins (G.orderedEnds e) (G.ends e).1 (G.ends e).2 := by
  unfold Joins pairGraph orderedEnds
  dsimp only [id]
  split
  · exact Or.inl (Prod.eta _).symm
  · exact Or.inr rfl

theorem orderedEnds_sorted [LinearOrder V] (G : Graph V E) (e : E) :
    (G.orderedEnds e).1 ≤ (G.orderedEnds e).2 := by
  unfold orderedEnds
  dsimp only
  split
  · assumption
  · exact le_of_not_ge (by assumption)

theorem orderedEnds_same_iff [LinearOrder V] (G : Graph V E) (e f : E) :
    G.orderedEnds e=G.orderedEnds f ↔ G.Parallel e f := by
  constructor
  · exact ParallelCollapse.same_projection_parallel G.orderedEnds G.orderedEnds_joins
  · intro h
    rcases h with h|h
    · simp [orderedEnds,h]
    · unfold orderedEnds
      rw [h]
      dsimp only
      by_cases hxy : (G.ends f).1 ≤ (G.ends f).2
      · by_cases hyx : (G.ends f).2 ≤ (G.ends f).1
        · have he := le_antisymm hxy hyx
          simp only [hxy,hyx,ite_true]
          exact Prod.ext he.symm he
        · simp only [hxy,hyx,ite_true,ite_false]
      · have hyx := le_of_not_ge hxy
        simp [hxy,hyx]

/-- Every retained allowed pair is uniquely ordered. With loops deleted,
the retained supports are genuinely simple. The ambient unused IDs do
not affect the subdivision population. -/
theorem ordered_support_simple [LinearOrder V] (G : Graph V E) (A : Finset E)
    (hA : ∀ e∈A, (G.ends e).1 ≠ (G.ends e).2) :
    (∀ p∈A.image G.orderedEnds, p.1<p.2) ∧
    (∀ p∈A.image G.orderedEnds, ∀ q∈A.image G.orderedEnds,
      (pairGraph V).Parallel p q → p=q) := by
  constructor
  · intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    have H := hA e he
    have hne : (G.orderedEnds e).1≠(G.orderedEnds e).2 := by
      unfold orderedEnds
      dsimp only
      split
      · exact H
      · exact Ne.symm H
    exact lt_of_le_of_ne (G.orderedEnds_sorted e) hne
  · intro p hp q hq h
    rcases h with h|h
    · exact h
    · change p=(q.2,q.1) at h
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hq
      have he := G.orderedEnds_sorted e
      have hf := G.orderedEnds_sorted f
      rw [h] at he
      exact h.trans (Prod.ext (le_antisymm he hf) (le_antisymm hf he))

theorem weightedCount_merge_parallel [Fintype V] [LinearOrder V] [Fintype E]
    (G : Graph V E) (A : Finset E) (w : E→ℕ) :
    weightedCount G w A =
      weightedCount (pairGraph V) (Bundles.weight G.orderedEnds A w) (A.image G.orderedEnds) :=
  by
    convert ParallelCollapse.weightedCount_collapse G.orderedEnds G.orderedEnds_joins A w using 1
    apply congrArg (weightedCount (pairGraph V) (Bundles.weight G.orderedEnds A w))
    ext p
    simp only [Finset.mem_image]

end Graph
end
end Kuratowski

