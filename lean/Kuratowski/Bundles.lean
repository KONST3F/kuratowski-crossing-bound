import Kuratowski.Mass

/-! Exact distributive weighting over independent parallel-edge choices. -/
namespace Kuratowski.Bundles
open Classical
open scoped BigOperators
noncomputable section
universe u v
variable {E : Type u} {F : Type v}

def fiber (π : E→F) (A : Finset E) (x : F) : Finset E :=
  A.filter fun e => π e=x

def weight (π : E→F) (A : Finset E) (w : E→ℕ) (x : F) : ℕ :=
  ∑ e ∈ fiber π A x, w e

def chooseSupport (S : Finset F) (p : ∀ x∈S,E) : Finset E :=
  S.attach.image (fun a => p a.val a.property)

def expand (π : E→F) (A : Finset E) (S : Finset F) : Finset (Finset E) :=
  (S.pi (fiber π A)).image (chooseSupport S)

theorem selected (π : E→F) {A : Finset E} {S : Finset F} {p : ∀ x∈S,E}
    (hp : p∈S.pi (fiber π A)) (x : F) (hx : x∈S) :
    p x hx∈A ∧ π (p x hx)=x :=
  Finset.mem_filter.mp (Finset.mem_pi.mp hp x hx)

theorem mem_chooseSupport {S : Finset F} (p : ∀ x∈S,E) (e : E) :
    e∈chooseSupport S p ↔ ∃ x : S, p x.val x.property=e := by
  simp [chooseSupport]

theorem choose_subset (π : E→F) {A : Finset E} {S : Finset F} {p : ∀ x∈S,E}
    (hp : p∈S.pi (fiber π A)) : chooseSupport S p⊆A := by
  intro e he
  obtain ⟨x,rfl⟩ := (mem_chooseSupport p _).mp he
  exact (selected π hp x.val x.property).1

theorem choose_image (π : E→F) {A : Finset E} {S : Finset F} {p : ∀ x∈S,E}
    (hp : p∈S.pi (fiber π A)) : (chooseSupport S p).image π=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,rfl⟩ := (mem_chooseSupport p _).mp he
    simpa only [(selected π hp a.val a.property).2] using a.property
  · intro hx
    exact Finset.mem_image.mpr ⟨p x hx,(mem_chooseSupport p _).mpr ⟨⟨x,hx⟩,rfl⟩,
      (selected π hp x hx).2⟩

theorem choose_inj (π : E→F) {A : Finset E} {S : Finset F} {p : ∀ x∈S,E}
    (hp : p∈S.pi (fiber π A)) :
    Function.Injective (fun a : S => p a.val a.property) := by
  intro a b h
  apply Subtype.ext
  exact (selected π hp a.val a.property).2.symm.trans
    ((congrArg π h).trans (selected π hp b.val b.property).2)

theorem chooseSupport_inj (π : E→F) (A : Finset E) (S : Finset F) :
    Set.InjOn (chooseSupport (E:=E) S) (↑(S.pi (fiber π A)) : Set (∀ x∈S,E)) := by
  intro p hp q hq h
  funext x hx
  have he : p x hx∈chooseSupport S p := (mem_chooseSupport p _).mpr ⟨⟨x,hx⟩,rfl⟩
  rw [h] at he
  obtain ⟨a,ha⟩ := (mem_chooseSupport q _).mp he
  have H := (selected π hq a.val a.property).2.symm.trans
    ((congrArg π ha).trans (selected π hp x hx).2)
  have heq : a=(⟨x,hx⟩ : S) := Subtype.ext H
  exact ha.symm.trans (congrArg (fun a : S=>q a.val a.property) heq)

theorem expand_sum (π : E→F) (A : Finset E) (S : Finset F) (w : E→ℕ) :
    ∑ T ∈ expand π A S, edgeMass w T = edgeMass (weight π A w) S := by
  rw [expand,Finset.sum_image (chooseSupport_inj π A S)]
  change (∑ p ∈ S.pi (fiber π A), edgeMass w (chooseSupport S p)) =
    ∏ x ∈ S, ∑ e ∈ fiber π A x, w e
  rw [Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [edgeMass,chooseSupport,Finset.prod_image (choose_inj π hp).injOn]

theorem expand_image {π : E→F} {A : Finset E} {S : Finset F} {T : Finset E}
    (h : T∈expand π A S) : T.image π=S := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  exact choose_image π hp

theorem mem_expand_of_inj {π : E→F} {A T : Finset E}
    (h : T⊆A) (hinj : Set.InjOn π T) : T∈expand π A (T.image π) := by
  let S := T.image π
  have hchoose (x : F) (hx : x∈S) : ∃ e∈T, π e=x := Finset.mem_image.mp hx
  let p (x : F) (hx : x∈S) := (hchoose x hx).choose
  have hp (x : F) (hx : x∈S) : p x hx∈T ∧ π (p x hx)=x := (hchoose x hx).choose_spec
  apply Finset.mem_image.mpr
  refine ⟨p,(Finset.mem_pi).mpr (fun x hx=>Finset.mem_filter.mpr ⟨h (hp x hx).1,(hp x hx).2⟩),?_⟩
  ext e
  rw [mem_chooseSupport]
  constructor
  · rintro ⟨x,rfl⟩
    exact (hp x.val x.property).1
  · intro he
    have hc : π e∈S := Finset.mem_image.mpr ⟨e,he,rfl⟩
    exact ⟨⟨π e,hc⟩,hinj (hp (π e) hc).1 he (hp (π e) hc).2⟩

end
end Kuratowski.Bundles

