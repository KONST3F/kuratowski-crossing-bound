import SeamScene
import TwoSumNativeBase

/-! Rename the physical dart alphabet without changing the coloured words,
or change just the palette. The latter allows erasing a colour but does
not create a coloured ribbon from an unpaired auxiliary slot. -/
namespace Kuratowski.Rotation.Painted
open Classical TwoSum
noncomputable section
variable {α β E F : Type}

theorem flat_rename (f : α → β) (W : FaceBook α) :
    (W.map (List.map f)).flatten = W.flatten.map f := by
  induction W with
  | nil => rfl
  | cons w W ih => simp only [List.map_cons,List.flatten_cons,ih,List.map_append]

theorem rails_rename (f : α → β) (ps : List (α × α)) :
    pairedDarts (ps.map (pairMap f)) = (pairedDarts ps).map f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun l => f p.1 :: f p.2 :: l) ih

theorem reach_rename (f : α → β) {W : FaceBook α} {ps : List (α × α)} {a b : α}
    (h : ForestReach W ps a b) :
    ForestReach (W.map (List.map f)) (ps.map (pairMap f)) (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | vertex h =>
    obtain ⟨w,hw,hx,hy⟩ := h
    exact .vertex ⟨_,List.mem_map_of_mem hw,List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩
  | edge he => exact .edge (List.mem_map.mpr ⟨_,he,rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

variable [DecidableEq α] [DecidableEq β]

theorem mate_rename (f : α → β) (hf : Function.Injective f)
    (ps : List (α × α)) (a : α) : treeMate (ps.map (pairMap f)) (f a) = f (treeMate ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have eq : swapDart (f x) (f y) (f a) = f (swapDart x y a) := by
      simp only [swapDart,hf.eq_iff,apply_ite f]
    change treeMate (ps.map (pairMap f)) (swapDart (f x) (f y) (f a)) = _
    rw [eq,ih]
    rfl

variable (S : Scene α E)

def Scene.rename (f : α → β) (hf : Function.Injective f) (g : β → Option E)
    (h : ∀ a, g (f a) = S.ink a) : Scene β E where
  W := S.W.map (List.map f)
  ps := S.ps.map (pairMap f)
  faces := S.faces.map (List.map f)
  ink := g
  clean := by rw [flat_rename]; exact S.clean.map hf
  words := by
    rintro u hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    simpa using S.words w hw
  live := by simpa using S.live
  fresh := by rw [rails_rename]; exact S.fresh.map hf
  fit := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb,hn⟩ := S.fit q hq
    rw [flat_rename]
    exact ⟨List.mem_map.mpr ⟨_,ha,rfl⟩,List.mem_map.mpr ⟨_,hb,rfl⟩,hf.ne hn⟩
  conn := by
    intro a ha b hb
    rw [flat_rename] at ha hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact reach_rename f (S.conn x hx y hy)
  ne := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    simpa using S.ne w hw
  arcs := by
    rw [weave_is_treeMate]
    apply rel_map f (treeMate S.ps) _ (mate_rename f hf S.ps)
    rw [← weave_is_treeMate]
    exact S.arcs
  euler := by simpa using S.euler
  paired := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (h _).trans ((S.paired q hq).trans (h _).symm)
  covered := by
    intro d hd hn
    rw [flat_rename] at hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    rw [h] at hn
    rw [rails_rename]
    exact List.mem_map.mpr ⟨a,S.covered a ha hn,rfl⟩

theorem Scene.rename_rows (f : α → β) (hf : Function.Injective f) (g : β → Option E)
    (h : ∀ a, g (f a) = S.ink a) : (S.rename f hf g h).rows = S.rows := by
  change (S.W.map (List.map f)).map (List.map g) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  exact List.map_map.trans (congrArg (fun k => w.map k) (funext h))

theorem Scene.real : Real S.rows := by
  let f : α → α ⊕ ℕ := Sum.inl
  let g : α ⊕ ℕ → Option E := Sum.elim S.ink (fun _ => none)
  exact ⟨α ⊕ ℕ,inferInstance,inferInstance,S.rename f Sum.inl_injective g (fun _ => rfl),
    (S.rename_rows f Sum.inl_injective g (fun _ => rfl)) ▸ List.Perm.refl _⟩

theorem Real.reink {W : Bag E} (h : Real W) (f : Option E → Option F) (hn : f none = none) :
    Real (W.map (List.map f)) := by
  obtain ⟨A,d,i,S,r⟩ := h
  let T : Scene A F := { S with
    ink := f ∘ S.ink
    paired := fun p hp => congrArg f (S.paired p hp)
    covered := fun a ha ht => S.covered a ha (fun h => ht ((congrArg f h).trans hn)) }
  apply T.real.perm
  apply List.Perm.trans _ (r.map (List.map f))
  have eq : T.rows = S.rows.map (List.map f) := by
    unfold Scene.rows
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    change w.map (f ∘ S.ink) = (w.map S.ink).map f
    rw [List.map_map]
  rw [eq]

#print axioms Scene.real
#print axioms Real.reink
end
end Kuratowski.Rotation.Painted
