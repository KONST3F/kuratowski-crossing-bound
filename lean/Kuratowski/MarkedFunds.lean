import Kuratowski.MarkedPlan
import Kuratowski.OnePartLedger

/-! The cost of a physical request is paid by one or two distinct
subdivision edge sets. No weighting choice enters the assignment. -/
namespace Kuratowski.OnePart
open Classical CoreBridges OnePartLedger
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {X : Subdivision k.graph G}
variable {core T R S : Finset E} {L : List E}

def faceValue (w : E → ℕ) (R : Finset E) (L : List E) : ℕ :=
  edgeMass w R * max 1 (L.map w).sum

theorem retained (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    (hR : R ⊆ S \ core) {e : E} (he : e ∈ core) (hs : e ∈ S) :
    edgeMass w R * w e ≤ edgeMass w S := by
  have hn : e ∉ R := fun h => (Finset.mem_sdiff.mp (hR h)).2 he
  have sub : insert e R ⊆ S :=
    Finset.insert_subset hs (hR.trans Finset.sdiff_subset)
  rw [Nat.mul_comm,← show edgeMass w (insert e R) = w e * edgeMass w R from
    Finset.prod_insert hn]
  exact edgeMass_mono w hw sub

theorem one_retained (w : E → ℕ) (hw : ∀ e, 1 ≤ w e)
    (hR : R ⊆ S \ core) (len : L.length ≤ 1) (old : ∀ e∈L, e∈core)
    (paid : ∀ e∈L, e∈S) :
    faceValue w R L ≤ edgeMass w S := by
  rcases L with _|⟨e,_|⟨f,r⟩⟩
  · simpa [faceValue] using edgeMass_mono w hw (hR.trans Finset.sdiff_subset)
  · simpa [faceValue,max_eq_right (hw e)] using
      retained w hw hR (old e (by simp)) (paid e (by simp))
  · simp at len

theorem Settles.bundle (h : Settles G core T L) (sub : R ⊆ T)
    (old : ∀ e∈L, e∈core) :
    ∃ B : Finset (Finset E), (∀ S∈B, IsKuratowski G S ∧ S \ core=T) ∧
      ∀ w : E → ℕ, (∀ e, 1 ≤ w e) → faceValue w R L ≤ ∑ S ∈ B, edgeMass w S := by
  rcases L with _|⟨e,_|⟨f,_|⟨g,r⟩⟩⟩
  · obtain ⟨S,hS,hT,_⟩ := h
    refine ⟨{S},by simpa only [Finset.mem_singleton,forall_eq] using And.intro hS hT,?_⟩
    intro w hw
    rw [Finset.sum_singleton]
    exact one_retained w hw (hT.symm ▸ sub) (by simp) old (by simp)
  · obtain ⟨S,hS,hT,he⟩ := h
    refine ⟨{S},by simpa only [Finset.mem_singleton,forall_eq] using And.intro hS hT,?_⟩
    intro w hw
    rw [Finset.sum_singleton]
    exact one_retained w hw (hT.symm ▸ sub) (by simp) old (by simpa using he)
  · obtain ⟨S,U,hS,hU,hT,hV,he,hf,hne⟩ := h
    refine ⟨{S,U},?_,?_⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro s (rfl|rfl)
      · exact ⟨hS,hT⟩
      · exact ⟨hU,hV⟩
    intro w hw
    have h₀ : 1 ≤ w e + w f := (hw e).trans (Nat.le_add_right _ _)
    rw [Finset.sum_pair hne]
    simp only [faceValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      max_eq_right h₀,Nat.mul_add]
    exact Nat.add_le_add (retained w hw (hT.symm ▸ sub) (old e (by simp)) he)
      (retained w hw (hV.symm ▸ sub) (old f (by simp)) hf)
  · exact False.elim h

theorem Physical.paid_old (B : Physical X) (M : Mode k) (s t : Site k) :
    ∀ e ∈ B.pay M s t, e ∈ X.edges := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact (X.mem_edges _).mpr ⟨i,B.onWire i⟩

#print axioms Settles.bundle
end
end Kuratowski.OnePart
