import Kuratowski.Graph
import Mathlib.Tactic.Tauto
import Kuratowski.ZeroJoin
import Kuratowski.CircularOwnership

/-! Expansion of the circular ownership dichotomy to the exact two lists of
spokes. At a shared contact the order of the two new darts is chosen locally. -/
namespace Kuratowski.Zero
open CircularOwnership
open scoped Classical
noncomputable section
variable {V : Type} (p : Bool ↪ V) (o : V → Owner) (f : V → Bool)

def tags (x : V) : List (V×V) :=
  match o x with
  | .one s => [(x,p s)]
  | .shared => [(x,p (f x)),(x,p (!f x))]

def block (p : Bool ↪ V) (s : Bool) (L : List V) := L.map (fun x => (x,p s))

theorem tags_head {x : V} {d : V×V} (h : d∈tags p o f x) : d.1=x := by
  cases ho : o x with
  | one b =>
    simp [tags,ho] at h
    exact h ▸ rfl
  | shared =>
    simp [tags,ho] at h
    rcases h with rfl|rfl <;> rfl

theorem tags_mem {x : V} {d : V×V} :
    d∈tags p o f x ↔ d.1=x ∧ ∃ b, d.2=p b ∧ Admits o x b := by
  obtain ⟨z,w⟩ := d
  cases ho : o x with
  | one b => simp [tags,ho,Admits,eq_comm]
  | shared =>
    cases hf : f x <;> simp [tags,ho,hf,Admits,Bool.exists_bool] <;> tauto

theorem tags_nd (x : V) : (tags p o f x).Nodup := by
  cases ho : o x with
  | one b => simp [tags,ho]
  | shared =>
    have h : p (f x) ≠ p (!f x) := p.injective.ne (by cases f x <;> decide)
    simp [tags,ho,h]

theorem tags_flat_nd (L : List V) (h : L.Nodup) : (L.flatMap (tags p o f)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => tags_nd p o f x,?_⟩
  apply h.imp
  intro x y hxy d hx hy
  exact hxy ((tags_head p o f hx).symm.trans (tags_head p o f hy))

theorem mono_block (L : List V) (s : Bool) (h : Monochrome o s L) :
    L.flatMap (tags p o f) = block p s L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]
    simp [tags,block,h x List.mem_cons_self]

theorem split_blocks {T : List V} (hn : T.Nodup) (hs : SplitOrder o T) :
    ∃ (s : Bool) (f : V → Bool) (L R : List V),
      T.flatMap (tags p o f) ~r (block p s L ++ block p (!s) R) := by
  cases hs with
  | zero s L R hL hM hR =>
    let f : V → Bool := fun _ => s
    refine ⟨s,f,L,R,?_⟩
    have hh := rotatedFlatMap hL (tags p o f)
    rwa [List.flatMap_append,mono_block p o f _ _ hM,mono_block p o f _ _ hR] at hh
  | one s x L R hx hL hM hR =>
    let f : V → Bool := fun _ => !s
    refine ⟨s,f,x::L,R++[x],?_⟩
    have hh := rotatedFlatMap hL (tags p o f)
    rw [List.flatMap_cons,List.flatMap_append,mono_block p o f _ _ hM,
      mono_block p o f _ _ hR] at hh
    apply hh.trans
    have ht : tags p o f x=[(x,p (!s)),(x,p s)] := by simp [tags,hx,f]
    rw [ht]
    simpa [block] using (List.IsRotated.cons_append_singleton
      (a:=(x,p (!s))) (l:=(x,p s)::(block p s L++block p (!s) R)))
  | two s x y L R hx hy hL hM hR =>
    have hxy : x≠y := fun e => (List.nodup_cons.mp (hL.nodup_iff.mp hn)).1
      (List.mem_append_right _ (e.symm ▸ List.mem_cons_self))
    let f : V → Bool := fun z => if z=x then !s else s
    refine ⟨s,f,x::(L++[y]),y::(R++[x]),?_⟩
    have hh := rotatedFlatMap hL (tags p o f)
    rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,
      mono_block p o f _ _ hM,mono_block p o f _ _ hR] at hh
    apply hh.trans
    have ht : tags p o f x=[(x,p (!s)),(x,p s)] := by simp [tags,hx,f]
    have hu : tags p o f y=[(y,p s),(y,p (!s))] := by simp [tags,hy,f,Ne.symm hxy]
    rw [ht,hu]
    simpa [block] using (List.IsRotated.cons_append_singleton
      (a:=(x,p (!s))) (l:=(x,p s)::(block p s L++(y,p s)::(y,p (!s))::block p (!s) R)))

theorem block_end {s : Bool} {L : List V} {d : V×V} (h : d∈block p s L) :
    d.2=p s := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  rfl

#print axioms split_blocks
end
end Kuratowski.Zero
