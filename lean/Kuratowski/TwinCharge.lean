import Kuratowski.TwinInk

/-! Charges are conserved one old turn at a time. A duplicate bend
has a blank transverse slot, so both new charges are zero. -/
namespace Kuratowski.Twin
open Rotation Slot PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V E E' : Type} {F : Finset E} {F' : Finset E'}
    {O : FaceBook α} {R : List (α×α)} {P : List (Plate α)}
    {φ : α → Option F} {a : F}
    {L : Extension F F' a} {w : E→ℕ} {v : E'→ℕ}

def Extension.Balance (L : Extension F F' a) (w : E→ℕ) (v : E'→ℕ) :=
  ∀ e : F, w e.val=v (L.lift e).val + if e=a then v L.b.val else 0

theorem Extension.Balance.single (h : L.Balance w v) {x : Option F}
    (hx : x≠some a) :
    Pieces.ticket F' v (x.map L.lift)=Pieces.ticket F w x := by
  cases x with
  | none => rfl
  | some e =>
    have he : e≠a := fun h₁ => hx (by rw [h₁])
    change v (L.lift e).val = w e.val
    rw [h e,ite_eq_right he,Nat.add_zero]

theorem Extension.Balance.double (h : L.Balance w v) (s : Bool) :
    Pieces.ticket F' v (L.recolour s (some a)) + Pieces.ticket F' v (L.recolour (!s) (some a))=
    Pieces.ticket F w (some a) := by
  cases s <;> simp [Extension.recolour,Pieces.ticket,h a,Nat.add_comm]

theorem Extension.recolour_ne (L : Extension F F' a) (s : Bool)
    {x y : Option F} (h : ∀ e : F,x=some e → y≠some e) (e : F')
    (hx : L.recolour s x=some e) : y.map L.lift≠some e := by
  intro hy
  cases y with
  | none => contradiction
  | some d =>
    have he := Option.some.inj hy
    subst e
    unfold recolour at hx
    split at hx
    · exact L.fresh d (Option.some.inj hx.symm)
    · cases x with
      | none => contradiction
      | some f =>
        exact h f rfl (congrArg some (L.lift.injective (Option.some.inj hx.symm)))

theorem Plate.peripheral (L : Extension F F' a) {t : Plate α} (ha : t.Aligned φ a)
    (P : List (Plate α)) (dir : α→Bool) :
    L.ink P φ dir ((t.side.map (fun p => front p.1)).getD (gap t.x))=(t.aux φ).map L.lift ∧
    L.ink P φ dir ((t.side.map (fun p => front p.2)).getD (gap t.z))=(t.aux φ).map L.lift := by
  cases hs : t.side with
  | none => simp [Extension.ink,Plate.aux,hs]
  | some p =>
    obtain ⟨y,z⟩ := p
    have hh := ha.2.2.1
    rw [Plate.aux,hs] at hh
    change φ y≠some a at hh
    simp [Extension.ink,Extension.recolour,Plate.aux,hs,ha.2.1 y z hs,hh]

theorem Source.turn [DecidableEq α] (H : Source O P R φ a)
    (L : Extension F F' a) (dir : α→Bool)
    (hor : ∀ t∈P, φ t.x=some a → dir t.z= !dir t.x)
    (t : Plate α) (ht : t∈P) :
    (∀ q∈t.inflate (flags P φ a),Quad.good (L.ink P φ dir) q) ∧
    ∀ w v, L.Balance w v →
      ((t.inflate (flags P φ a)).map (Quad.price (L.ink P φ dir) v)).sum=t.price φ w := by
  have ha := H.tiles t ht
  obtain ⟨hy,hw⟩ := Plate.peripheral L ha P dir
  have hx : t.x∈t.word := by cases h : t.side <;> simp [Plate.word,h]
  have hz : t.z∈t.word := by cases h : t.side <;> simp [Plate.word,h]
  have hi : L.ink P φ dir (link t.x)=(t.aux φ).map L.lift := by
    simp [Extension.ink,dye,station_at H.surface.nd ht hx]
  have hj : L.ink P φ dir (link t.z)=(t.aux φ).map L.lift := by
    simp [Extension.ink,dye,station_at H.surface.nd ht hz]
  have hnx := L.recolour_ne (dir t.x) ha.2.2.2
  have hnz := L.recolour_ne (dir t.z) ha.2.2.2
  by_cases hs : φ t.x = some a
  · have hd := hor t ht hs
    have sel : (flags P φ a).on t.x=true := by simp [flags,hs]
    simp only [Plate.inflate,sel,ite_true]
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · simp only [Quad.good,hi,hw]
        exact ⟨by simp [Extension.ink,ha.1,hd],trivial,hnx⟩
      · obtain rfl := List.mem_singleton.mp hq
        simp only [Quad.good,hj,hy]
        exact ⟨by simp [Extension.ink,ha.1,hd],trivial,by rw [Extension.ink,ha.1]; exact hnz⟩
    · intro w v h
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Quad.price,Plate.price,hi,hj]
      simp only [Extension.ink,ha.1,hs,hd]
      rw [← Nat.add_mul,h.double,h.single ha.2.2.1]
  · have sel : (flags P φ a).on t.x=false := by simp [flags,hs]
    simp only [Plate.inflate,sel,Bool.false_eq_true,ite_false]
    constructor
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simp only [Quad.good,hy,hw]
      exact ⟨by simp [Extension.ink,Extension.recolour,ha.1,hs],trivial,hnx⟩
    · intro w v h
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Quad.price,Plate.price,hy]
      simp only [Extension.ink,Extension.recolour,hs,false_and,ite_false]
      rw [h.single hs,h.single ha.2.2.1]

theorem sum_flat {β : Type} (P : List α) (A : α → List β) (f : β → ℕ) (g : α → ℕ)
    (h : ∀ t∈P,((A t).map f).sum=g t) :
    ((P.flatMap A).map f).sum=(P.map g).sum := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,h t (by simp),
      ih (fun q hq => h q (by simp [hq])),List.map_cons,List.sum_cons]

#print axioms Source.turn
end
end Kuratowski.Twin
