import Kuratowski.MarkedPurses
import Kuratowski.RibPayment
import ResumeGeometryPhysical

/-! A crossed real rib is recognized by its edge label; the rest of
the exterior trace determines the thread, without using the drawing. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] feetFintype
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

theorem cost_pair (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) {e f : E} (h : e≠f)
    {S : Finset E} (he : e∈S) (hf : f∈S) : w e * w f ≤ edgeMass w S := by
  rw [← OnePartLedger.edgeMass_pair w h]
  exact OnePartLedger.edgeMass_mono w hw
    (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf))

theorem sum_vouchers {I J : Type} [Fintype I] (U : Finset J) (f : J → ℕ)
    (pay : I → ℕ) (B : I → J) (sub : ∀ i, B i ∈ U)
    (inj : Function.Injective B) (paid : ∀ i, pay i ≤ f (B i)) :
    ∑ i,pay i ≤ ∑ j∈U,f j := by
  refine sum_cell U f pay (fun i => {B i}) (fun i => Finset.singleton_subset_iff.mpr (sub i))
    (fun i j x hi hj => inj ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)))
    (fun i => ?_)
  rw [Finset.sum_singleton]; exact paid i

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

theorem trace_inj : Function.Injective P.trace := by
  intro r s h
  have eq := P.zone_identifies (P.edge_zone r) (P.trace_zone s (h ▸ P.trace_contains r))
  rcases r with ⟨C,l⟩|e <;> rcases s with ⟨C',m⟩|f
  · have : C = C' := Sum.inl.inj eq
    subst C'
    have hm : l=m := Sum.inl.inj ((P.alloc C).trace.injective (a₁:=.inl l) (a₂:=.inl m) h)
    rw [hm]
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Sum.inr.inj eq)

theorem chord_trace {r s : P.Thread} {e f : E} (he : chord P.D e)
    (hf : chord P.D f) (h : insert e (P.trace r) = insert f (P.trace s)) :
    r=s ∧ e=f := by
  have mem : e∈insert f (P.trace s) := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp mem with rfl|hs
  · refine ⟨P.trace_inj ?_,rfl⟩
    have hr : e∉P.trace r := fun x => P.off_chord _ (P.trace_zone r x) he
    have hs : e∉P.trace s := fun x => P.off_chord _ (P.trace_zone s x) he
    simpa [hr,hs] using congrArg (fun t : Finset E => t.erase e) h
  · exact (P.off_chord _ (P.trace_zone s hs) he).elim

abbrev RibKey := {z : P.Thread × P.M.Rib × F // P.rib z.2.1 = some z.2.2 ∧
  P.M.ribCode z.2.1 ∈ P.M.chords (P.fromSite z.1) (P.toSite z.1)}

theorem chord_bundle :
    ∃ B : P.RibKey → Finset E, Function.Injective B ∧ ∀ z,
      IsKuratowski G (B z) ∧ B z \ P.D.edges = insert z.val.2.2.val (P.trace z.val.1) := by
  have h (z : P.RibKey) := P.chord_payment z.val.1 z.val.2.1 z.val.2.2 z.property.1 z.property.2
  refine ⟨fun z => (h z).choose,?_,fun z => (h z).choose_spec⟩
  intro z t ht
  change (h z).choose=(h t).choose at ht
  have eq := (h z).choose_spec.2
  rw [ht,(h t).choose_spec.2] at eq
  obtain ⟨h0,h1⟩ := P.chord_trace (P.rib_chord t.property.1) (P.rib_chord z.property.1) eq
  have ee : z.val.2.2=t.val.2.2 := Subtype.ext h1.symm
  have hz := z.property.1
  rw [ee] at hz
  exact Subtype.ext (Prod.ext h0.symm (Prod.ext (P.rib_inj hz t.property.1) ee))

def centreEdge (b : Bool) := (P.M.physical P.D).atWire (Mode.diagonals k b)

theorem base_budget (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    w (P.centreEdge false) * w (P.centreEdge true) ≤ edgeMass w P.D.edges := by
  refine cost_pair w hw (P.M.physical_inj P.D |>.ne ?_)
    (P.M.physical_mem P.D _) (P.M.physical_mem P.D _)
  cases k <;> intro h <;> cases h

variable [Fintype E]
def ribCost (w : E → ℕ) :=
  ∑ z : P.RibKey, w (P.edge z.val.1) * w z.val.2.2.val

theorem rib_budget (w : E → ℕ) (hw : ∀ e, 1 ≤ w e) :
    P.ribCost w ≤ ∑ S ∈ P.ribPool,edgeMass w S := by
  obtain ⟨B,hB,h⟩ := P.chord_bundle
  refine sum_vouchers _ _ _ B ?_ hB ?_
  · intro z
    obtain ⟨h0,h1⟩ := h z
    have es := P.exterior_active (S:=B z) (by
      rw [h1]
      exact Finset.insert_subset z.val.2.2.property ((P.trace_zone _).trans (P.zone_active _)))
    exact Finset.mem_filter.mpr ⟨(mem_kuratowskiSets _ _ _).mpr ⟨es,h0⟩,
      z.val.2.2.val,h1.symm ▸ Finset.mem_insert_self _ _,P.rib_chord z.property.1⟩
  · intro z
    have hn : P.edge z.val.1 ≠ z.val.2.2.val :=
      fun h => P.off_chord _ (P.edge_zone z.val.1) (h.symm ▸ P.rib_chord z.property.1)
    have sub : insert z.val.2.2.val (P.trace z.val.1) ⊆ B z := by
      rw [← (h z).2]; exact Finset.sdiff_subset
    exact cost_pair w hw hn (sub (Finset.mem_insert_of_mem (P.trace_contains z.val.1)))
      (sub (Finset.mem_insert_self _ _))

#print axioms base_budget
#print axioms rib_budget
end Plan
end
end Kuratowski.OnePart
