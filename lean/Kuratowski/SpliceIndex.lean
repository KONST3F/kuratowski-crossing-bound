import Kuratowski.Lifting

/-! Exact index reparametrization for replacing one wire edge by a path. -/
namespace Kuratowski.SpliceIndex
universe u v
open Classical
noncomputable section

def vertexTag {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1+1)) :
    Fin (m+1) ⊕ Fin (n+1) :=
  if h : x.val≤i.val then
    Sum.inl ⟨x.val,by have := i.isLt; omega⟩
  else if h' : x.val<i.val+n then
    Sum.inr ⟨x.val-i.val,by omega⟩
  else
    Sum.inl ⟨x.val-n+1,by have := x.isLt; have := i.isLt; omega⟩

def vertexBack {m n : ℕ} (i : Fin m) (z : Fin (m+1) ⊕ Fin (n+1)) : ℕ :=
  z.elim (fun a => if a.val≤i.val then a.val else a.val+n-1) (fun a => i.val+a.val)

theorem vertexTag_left {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1+1))
    (h : x.val≤i.val) : vertexTag i q x = Sum.inl ⟨x.val,by have := i.isLt; omega⟩ := by
  simp [vertexTag,h]

theorem vertexTag_inside {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1+1))
    (h : i.val<x.val) (h' : x.val<i.val+n) :
    vertexTag i q x = Sum.inr ⟨x.val-i.val,by omega⟩ := by
  simp [vertexTag,Nat.not_le.mpr h,h']

theorem vertexTag_right {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1+1))
    (h : i.val+n≤x.val) :
    vertexTag i q x = Sum.inl ⟨x.val-n+1,by have := x.isLt; omega⟩ := by
  simp [vertexTag,show ¬ x.val≤i.val by omega,Nat.not_lt.mpr h]

theorem vertex_back_tag {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1+1)) :
    vertexBack i (vertexTag i q x)=x.val := by
  by_cases h : x.val≤i.val
  · rw [vertexTag_left _ _ _ h]
    simp [vertexBack,h]
  · by_cases h' : x.val<i.val+n
    · rw [vertexTag_inside _ _ _ (by omega) h']
      simp only [vertexBack,Sum.elim_inr]
      omega
    · rw [vertexTag_right _ _ _ (by omega)]
      simp only [vertexBack,Sum.elim_inl,show ¬x.val-n+1≤i.val by omega,ite_false]
      omega

theorem vertexTag_injective {m n : ℕ} (i : Fin m) (q : 0<n) :
    Function.Injective (vertexTag i q) := by
  intro x y he
  exact Fin.ext ((vertex_back_tag i q x).symm.trans ((congrArg (vertexBack i) he).trans (vertex_back_tag i q y)))

theorem vertexTag_inner_bounds {m n : ℕ} (i : Fin m) (q : 0<n)
    (x : Fin (m+n-1+1)) {a : Fin (n+1)} (ha : vertexTag i q x = Sum.inr a) :
    a≠0 ∧ a≠Fin.last n := by
  by_cases h : x.val≤i.val
  · rw [vertexTag_left _ _ _ h] at ha
    cases ha
  · by_cases h' : x.val<i.val+n
    · rw [vertexTag_inside _ _ _ (by omega) h'] at ha
      have hh := congrArg Fin.val (Sum.inr.inj ha)
      constructor
      · intro H
        subst a
        change x.val-i.val=0 at hh
        omega
      · intro H
        subst a
        change x.val-i.val=n at hh
        omega
    · rw [vertexTag_right _ _ _ (by omega)] at ha
      cases ha

def edgeTag {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1)) :
    {a : Fin m // a≠i} ⊕ Fin n :=
  if h : x.val<i.val then
    Sum.inl ⟨⟨x.val,by have := i.isLt; omega⟩,by
      intro hh
      have hv := congrArg Fin.val hh
      change x.val=i.val at hv
      omega⟩
  else if h' : x.val<i.val+n then
    Sum.inr ⟨x.val-i.val,by omega⟩
  else
    Sum.inl ⟨⟨x.val-n+1,by have := x.isLt; omega⟩,by
      intro hh
      have hv := congrArg Fin.val hh
      change x.val-n+1=i.val at hv
      omega⟩

def edgeBack {m n : ℕ} (i : Fin m) (z : {a : Fin m // a≠i} ⊕ Fin n) : ℕ :=
  z.elim (fun a => if a.val.val<i.val then a.val.val else a.val.val+n-1) (fun a => i.val+a.val)

theorem edgeTag_left {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1))
    (h : x.val<i.val) :
    edgeTag i q x = Sum.inl ⟨⟨x.val,by have := i.isLt; omega⟩,by
      intro hh
      have hv := congrArg Fin.val hh
      change x.val=i.val at hv
      omega⟩ := by
  simp [edgeTag,h]

theorem edgeTag_inside {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1))
    (h : i.val≤x.val) (h' : x.val<i.val+n) :
    edgeTag i q x = Sum.inr ⟨x.val-i.val,by omega⟩ := by
  simp [edgeTag,Nat.not_lt.mpr h,h']

theorem edgeTag_right {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1))
    (h : i.val+n≤x.val) :
    edgeTag i q x = Sum.inl ⟨⟨x.val-n+1,by have := x.isLt; omega⟩,by
      intro hh
      have hv := congrArg Fin.val hh
      change x.val-n+1=i.val at hv
      omega⟩ := by
  simp [edgeTag,show ¬x.val<i.val by omega,Nat.not_lt.mpr h]

theorem edge_back_tag {m n : ℕ} (i : Fin m) (q : 0<n) (x : Fin (m+n-1)) :
    edgeBack i (edgeTag i q x)=x.val := by
  by_cases h : x.val<i.val
  · rw [edgeTag_left _ _ _ h]
    change (if x.val<i.val then x.val else x.val+n-1)=x.val
    exact ite_eq_left h
  · by_cases h' : x.val<i.val+n
    · rw [edgeTag_inside _ _ _ (by omega) h']
      simp only [edgeBack,Sum.elim_inr]
      omega
    · rw [edgeTag_right _ _ _ (by omega)]
      simp only [edgeBack,Sum.elim_inl,show ¬x.val-n+1<i.val by omega,ite_false]
      omega

theorem edgeTag_injective {m n : ℕ} (i : Fin m) (q : 0<n) :
    Function.Injective (edgeTag i q) := by
  intro x y he
  exact Fin.ext ((edge_back_tag i q x).symm.trans ((congrArg (edgeBack i) he).trans (edge_back_tag i q y)))

theorem edgeTag_surjective {m n : ℕ} (i : Fin m) (q : 0<n) :
    Function.Surjective (edgeTag i q) := by
  intro t
  rcases t with a|a
  · have hb := a.val.isLt
    by_cases h : a.val.val<i.val
    · let j : Fin (m+n-1) := ⟨a.val.val,by omega⟩
      exact ⟨j,edgeTag_left i q j h⟩
    · have he : a.val.val≠i.val := fun H => a.property (Fin.ext H)
      let j : Fin (m+n-1) := ⟨a.val.val+n-1,by omega⟩
      refine ⟨j,(edgeTag_right _ _ _ (by change i.val+n≤a.val.val+n-1; omega)).trans ?_⟩
      congr 1
      apply Subtype.ext
      apply Fin.ext
      change a.val.val+n-1-n+1=a.val.val
      omega
  · have ha := a.isLt
    have hi := i.isLt
    let j : Fin (m+n-1) := ⟨i.val+a.val,by omega⟩
    refine ⟨j,(edgeTag_inside _ _ _ (by change i.val≤i.val+a.val; omega)
      (by change i.val+a.val<i.val+n; omega)).trans ?_⟩
    congr 1
    apply Fin.ext
    change i.val+a.val-i.val=a.val
    omega

end
end Kuratowski.SpliceIndex

