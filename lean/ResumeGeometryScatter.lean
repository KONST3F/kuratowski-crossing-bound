import ResumeGeometryExterior

/-! Inserting a complete ordered register of slots after prescribed
darts preserves the inventory and the connected vertex partition. -/
namespace Kuratowski.Rotation.Sweep
open Classical RoomSeams RoomSplice SpanningExtraction
noncomputable section

structure Scatter (A S : Type) where
  supply : List S
  clean : supply.Nodup
  full : ∀ s, s ∈ supply
  post : S → A

namespace Scatter
variable {A S : Type} [DecidableEq A] (T : Scatter A S)

def bucket (a : A) := T.supply.filter (fun s => decide (T.post s = a))
def atom (a : A) : List (A ⊕ S) := .inl a :: (T.bucket a).map Sum.inr
def word (l : List A) := l.flatMap T.atom
def book (w : FaceBook A) : FaceBook (A ⊕ S) := w.map T.word

theorem mem_bucket {s : S} {a : A} : s ∈ T.bucket a ↔ T.post s = a := by
  simp [bucket,T.full]

theorem bucket_nodup (a : A) : (T.bucket a).Nodup := T.clean.filter _

theorem bucket_unique (s : S) (h : ∀ t, T.post t = T.post s → t=s) :
    T.bucket (T.post s) = [s] := by
  have hp := (List.perm_ext_iff_of_nodup (T.bucket_nodup (T.post s))
    (show [s].Nodup by simp)).mpr (by
      intro t
      rw [mem_bucket,List.mem_singleton]
      exact ⟨h t,by rintro rfl; rfl⟩)
  exact List.perm_singleton.mp hp

theorem bucket_none (a : A) (h : ∀ s, T.post s ≠ a) : T.bucket a = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr (fun x hx => h _ (T.mem_bucket.mp hx))

theorem atom_iff (a : A) (x : A ⊕ S) :
    x ∈ T.atom a ↔ Sum.elim id T.post x = a := by
  cases x <;> simp [atom,T.mem_bucket]

theorem word_iff (l : List A) (x : A ⊕ S) :
    x ∈ T.word l ↔ Sum.elim id T.post x ∈ l := by
  simp [word,atom_iff T]

theorem flat (w : FaceBook A) : (T.book w).flatten = T.word w.flatten := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change T.word a ++ (T.book w).flatten = T.word (a ++ w.flatten)
    rw [ih,word,word,word,List.flatMap_append]

theorem book_iff (w : FaceBook A) (x : A ⊕ S) :
    x ∈ (T.book w).flatten ↔ Sum.elim id T.post x ∈ w.flatten := by
  rw [flat,word_iff]

theorem nodup {l : List A} (h : l.Nodup) : (T.word l).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.nodup_cons.mpr ⟨by simp,(T.bucket_nodup a).map Sum.inr_injective⟩
  · exact h.pairwise_of_forall_ne (fun a _ b _ hab =>
      List.disjoint_left.mpr fun x hx hy =>
        hab (((T.atom_iff a x).mp hx).symm.trans ((T.atom_iff b x).mp hy)))

theorem book_nodup {w : FaceBook A} (h : w.flatten.Nodup) : (T.book w).flatten.Nodup := by
  rw [flat]
  exact T.nodup h

theorem word_live {l : List A} (h : l ≠ []) : T.word l ≠ [] := by
  cases l
  · contradiction
  · exact List.cons_ne_nil _ _

theorem live {w : FaceBook A} (h : ∀ u ∈ w, u ≠ []) :
    ∀ u ∈ T.book w, u ≠ [] := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact T.word_live (h _ ht)

def ps (S : Type) (p : List (A×A)) : List ((A ⊕ S)×(A ⊕ S)) := p.map (onPairs Sum.inl)

theorem lift_reach {w : FaceBook A} {p : List (A×A)} {a b : A} (r : ForestReach w p a b) :
    ForestReach (T.book w) (ps S p) (.inl a) (.inl b) := by
  induction r with
  | refl => exact .refl _
  | vertex hs =>
    obtain ⟨u,hu,hx,hy⟩ := hs
    exact .vertex ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,(T.word_iff _ _).mpr hx,(T.word_iff _ _).mpr hy⟩
  | edge he => exact .edge (List.mem_map.mpr ⟨_,he,rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

theorem reach_old {w : FaceBook A} {p : List (A×A)} {x : A ⊕ S} (h : x ∈ (T.book w).flatten) :
    ForestReach (T.book w) (ps S p) x (.inl (Sum.elim id T.post x)) := by
  obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact .vertex ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,hx,(T.word_iff _ _).mpr ((T.word_iff t x).mp hx)⟩

theorem connected {w : FaceBook A} {p : List (A×A)} (h : Connected w p) :
    Connected (T.book w) (ps S p) := by
  intro x hx y hy
  exact .trans (T.reach_old hx) (.trans (T.lift_reach
    (h _ ((T.book_iff _ _).mp hx) _ ((T.book_iff _ _).mp hy))) (.symm (T.reach_old hy)))

end Scatter
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Scatter.connected
