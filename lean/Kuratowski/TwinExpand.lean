import Kuratowski.TwinExtract
import Kuratowski.TwinRender

/-! Apply the ribbon duplication to the active graph. Erasing one of
two parallel edges removed no vertex, and precisely one old price
needs to be split. -/
namespace Kuratowski.Twin
open SupportCuts
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {F : Finset E} {a b : E}

def restoreVertices (ha : a∈F) (hne : a≠b) (hp : G.Parallel a b) :
    Vert G (F.erase b) ≃ Vert G F where
  toFun x := ⟨x.val,by
    obtain ⟨e,he,hx⟩ := x.property
    exact ⟨e,(Finset.mem_erase.mp he).2,hx⟩⟩
  invFun x := ⟨x.val,by
    obtain ⟨e,he,hx⟩ := x.property
    by_cases h : e=b
    · subst e
      refine ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩,?_⟩
      rcases hp with he|he <;> rw [Graph.Incident,he]
      · exact hx
      · exact Or.symm hx
    · exact ⟨e,Finset.mem_erase.mpr ⟨h,he⟩,hx⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def kept (ha : a∈F) (hne : a≠b) : (Finset.univ : Finset ↥(F.erase b)) :=
  ⟨⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩⟩,Finset.mem_univ _⟩

def restore (ha : a∈F) (hb : b∈F) (hne : a≠b) :
    Extension Finset.univ (Finset.univ : Finset ↥F) (kept ha hne) where
  lift :=
    { toFun := fun e => ⟨⟨e.val.val,(Finset.mem_erase.mp e.val.property).2⟩,Finset.mem_univ _⟩
      inj' := fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun x : (Finset.univ : Finset ↥F) => x.val.val) h)) }
  b := ⟨⟨b,hb⟩,Finset.mem_univ _⟩
  fresh e h := (Finset.mem_erase.mp e.val.property).1
    (congrArg (fun x : (Finset.univ : Finset ↥F) => x.val.val) h)
  covers e := by
    by_cases h : e.val.val=b
    · exact Or.inr (Subtype.ext (Subtype.ext h))
    · exact Or.inl ⟨⟨⟨e.val.val,Finset.mem_erase.mpr ⟨h,e.val.property⟩⟩,Finset.mem_univ _⟩,rfl⟩

theorem restore_ends (ha : a∈F) (hb : b∈F) (hne : a≠b) (hp : G.Parallel a b) :
    Corresponds (native G (F.erase b)) (native G F)
      (restore ha hb hne) (restoreVertices ha hne hp) := by
  constructor
  · intro e; exact (native_joins _ _ _).mpr (Or.inl rfl)
  · apply (native_joins _ _ _).mpr
    change G.Joins b (G.ends a).1 (G.ends a).2
    rcases hp with h|h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl

theorem restore_prices (ha : a∈F) (hb : b∈F) (hne : a≠b) (w : E→ℕ) :
    (restore ha hb hne).Balance (fun e => Bundles.weight (redirect a b) F w e.val)
      (fun e => w e.val) := by
  intro e
  by_cases h : e=kept ha hne
  · rw [ite_eq_left h,h]
    exact weight_keep ha hb hne w
  · rw [ite_eq_right h,Nat.add_zero]
    obtain ⟨hne',he⟩ := Finset.mem_erase.mp e.val.property
    exact weight_else he (fun he' => h (Subtype.ext (Subtype.ext he'))) hne' w

theorem expand : Expand bookDevice := by
  intro V E _ _ G _ F _ a b ha hb hne hp w _ k hi
  obtain ⟨D,hD⟩ := hi
  obtain ⟨B,hB⟩ := expand_book render _ (restore_ends ha hb hne hp) D
  exact ⟨B,(hB _ _ (restore_prices ha hb hne w)).le.trans hD⟩

#print axioms expand
end
end Kuratowski.Twin
