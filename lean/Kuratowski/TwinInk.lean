import Kuratowski.TwinSource

/-! Each duplicate ribbon carries one of two edge names. Orientation
reverses at the opposite end of the ribbon and at the opposite
selected port of a turn. Thus a real colour never changes on a
ribbon, including on closed components. -/
namespace Kuratowski.Twin
open Rotation Slot PL.FragmentRecovery
open scoped Classical
noncomputable section

variable {α V E E' : Type} {F : Finset E} {F' : Finset E'}
    {O : FaceBook α} {R : List (α×α)} {P : List (Plate α)}
    {φ : α → Option F} {a : F}

structure Extension (F : Finset E) (F' : Finset E') (a : F) where
  lift : F ↪ F'
  b : F'
  fresh : ∀ e, lift e ≠ b
  covers : ∀ e : F', (∃ f, lift f=e) ∨ e=b

def Extension.recolour (L : Extension F F' a) (s : Bool) (x : Option F) :=
  if x=some a ∧ s=true then some L.b else x.map L.lift

def Extension.ink (L : Extension F F' a) (P : List (Plate α))
    (φ : α → Option F) (dir : α → Bool) : Slot α → Option F'
  | front d => L.recolour (dir d) (φ d)
  | back d => L.recolour (!dir d) (φ d)
  | link d => (dye P φ d).map L.lift
  | gap _ => none

theorem mem_back {δ : Flags α} {d : α} (h : back d ∈ slab δ d) : δ.on d=true := by
  cases hx : δ.on d <;> cases hj : δ.joint d <;> cases hb : δ.bend d <;>
    simp [slab,firstPair,hx,hj,hb] at h ⊢

theorem mem_link {δ : Flags α} {d : α} (h : link d ∈ slab δ d) :
    δ.on d=true ∧ δ.joint d=true := by
  cases hx : δ.on d <;> cases hj : δ.joint d <;> cases hb : δ.bend d <;>
    simp [slab,firstPair,hx,hj,hb] at h ⊢

theorem base_last {δ : Flags α} (d : α) : (lastSlot δ d).base=d := by
  cases h : δ.on d <;> simp [lastSlot,h,base]

theorem Source.ink_valid [DecidableEq α] (H : Source O P R φ a)
    (L : Extension F F' a) (dir : α→Bool)
    (hor : ∀ d,treeMate R d≠d → dir (treeMate R d)= !dir d) :
    ValidPaint (upRows (flags P φ a) O P) (upPairs (flags P φ a) P R)
      (L.ink P φ dir) := by
  intro s hs hp
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp (H.layout.flatten.mem_iff.mp hs)
  have he := slab_base hm
  subst d
  cases s with
  | gap d => exact (hp rfl).elim
  | front d =>
    change d∈(rows O P).flatten at hd
    have hc : φ d≠none := by
      intro h; exact hp (by simp [Extension.ink,Extension.recolour,h])
    obtain ⟨hne,hcol,hsw⟩ := H.paint _ hd hc
    rw [H.layout.front_mate hd]
    refine ⟨fun h => hne ((base_last _).symm.trans (congrArg base h)),?_,?_⟩
    · by_cases ha : φ d=some a
      · simp [Extension.ink,lastSlot,flags,hcol,ha,hor d hne]
      · simp [Extension.ink,Extension.recolour,lastSlot,flags,hcol,ha]
    · intro h
      have hh := H.layout.project h
      rw [base_last] at hh
      exact hsw hh
  | back d =>
    change d∈(rows O P).flatten at hd
    have hon : (flags P φ a).on d=true := mem_back hm
    have ha : φ d=some a := of_decide_eq_true hon
    obtain ⟨hne,hcol,hsw⟩ := H.paint _ hd (by simp [ha])
    have he := H.layout.last_mate hd
    rw [lastSlot,ite_eq_left hon] at he
    rw [he]
    exact ⟨by simp,by simp [Extension.ink,hcol,hor d hne],fun h => hsw (H.layout.project h)⟩
  | link d =>
    have hh := (H.layout.bar_mem d).mpr ⟨hd,mem_link hm⟩
    obtain ⟨e,he⟩ := paired_iff.mp hh
    rw [H.layout.link_mate hh,treeMate_of_chord H.layout.barsND he]
    have hn : d≠e :=
      he.elim (paired_neq H.layout.barsND) (fun h => Ne.symm (paired_neq H.layout.barsND h))
    have hc : dye P φ d=dye P φ e := he.elim H.bar_dye (fun h => (H.bar_dye h).symm)
    exact ⟨fun h => hn (Slot.link.inj h.symm),by simp [Extension.ink,hc],
      fun h => hn (link_unique h)⟩

#print axioms Source.ink_valid
end
end Kuratowski.Twin
