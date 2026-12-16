import Kuratowski.SplitRouting
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

namespace Kuratowski.UnitRouting

universe u v
variable {V : Type u} {E : Type v}

namespace Walk
variable {N : Network V E} {s t : V}

def length : {s t : V} → Walk N s t → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ w => w.length+1

def vertexAt : {s t : V} → (w : Walk N s t) → Fin (w.length+1) → V
  | _, _, .nil a => fun _ => a
  | _, _, .cons e w => Fin.cases (N.tail e) (vertexAt w)

def arcAt : {s t : V} → (w : Walk N s t) → Fin w.length → E
  | _, _, .nil _ => Fin.elim0
  | _, _, .cons e w => Fin.cases e (arcAt w)

theorem vertices_length (w : Walk N s t) : w.vertices.length=w.length+1 := by
  induction w with
  | nil a => rfl
  | cons e w ih => simp [vertices,length,ih]

@[simp] theorem vertexAt_first (w : Walk N s t) : w.vertexAt 0 = s := by cases w <;> rfl

@[simp] theorem vertexAt_last (w : Walk N s t) : w.vertexAt (Fin.last w.length) = t := by
  induction w with
  | nil a => rfl
  | cons e w ih =>
    change w.vertexAt (Fin.last w.length) = _
    exact ih

theorem vertexAt_eq_get (w : Walk N s t) (i : Fin (w.length+1)) :
    w.vertexAt i = w.vertices.get (Fin.cast w.vertices_length.symm i) := by
  induction w with
  | nil a =>
    have hh : i=0 := by
      apply Fin.ext
      have hi := i.isLt
      change i.val < 1 at hi
      change i.val = 0
      omega
    subst i
    rfl
  | cons e w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change Fin (w.length+1) at j
      change w.vertexAt j = (N.tail e :: w.vertices).get ⟨j.val+1,_⟩
      exact ih j

theorem mem_vertices_iff (w : Walk N s t) (x : V) :
    x ∈ w.vertices ↔ ∃ j : Fin (w.length+1), w.vertexAt j=x := by
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨Fin.cast w.vertices_length j, (w.vertexAt_eq_get _).trans (by simpa using hj)⟩
  · rintro ⟨j,hj⟩
    exact ⟨Fin.cast w.vertices_length.symm j, (w.vertexAt_eq_get j).symm.trans hj⟩

theorem vertexAt_injective (w : Walk N s t) (h : w.vertices.Nodup) :
    Function.Injective w.vertexAt := by
  intro i j hij
  rw [w.vertexAt_eq_get, w.vertexAt_eq_get] at hij
  have hh := (List.nodup_iff_injective_get.mp h) hij
  exact Fin.ext (congrArg (fun z : Fin w.vertices.length => z.val) hh)

theorem arcAt_tail (w : Walk N s t) (i : Fin w.length) :
    N.tail (w.arcAt i) = w.vertexAt i.castSucc := by
  induction w with
  | nil a => exact i.elim0
  | cons e w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change N.tail (w.arcAt j) = w.vertexAt j.castSucc
      exact ih j

theorem arcAt_head (w : Walk N s t) (i : Fin w.length) :
    N.head (w.arcAt i) = w.vertexAt i.succ := by
  induction w with
  | nil a => exact i.elim0
  | cons e w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change N.head e = w.vertexAt 0
      exact w.vertexAt_first.symm
    · change N.head (w.arcAt j) = w.vertexAt j.succ
      exact ih j

theorem positive_of_ne (w : Walk N s t) (h : s≠t) : 0 < w.length := by
  cases w with
  | nil a => exact False.elim (h rfl)
  | cons e w => exact Nat.zero_lt_succ _

def reindex {s' t' : V} (hs : s=s') (ht : t=t') (w : Walk N s t) : Walk N s' t' :=
  hs ▸ ht ▸ w

@[simp] theorem reindex_vertices {s' t' : V} (hs : s=s') (ht : t=t') (w : Walk N s t) :
    (w.reindex hs ht).vertices = w.vertices := by cases hs; cases ht; rfl

def ofTuple (N : Network V E) :
    (n : ℕ) → (f : Fin (n+1) → V) → (es : Fin n → E) →
      (∀ i, N.tail (es i)=f i.castSucc ∧ N.head (es i)=f i.succ) →
      Walk N (f 0) (f (Fin.last n))
  | 0, f, _, _ => .nil (f 0)
  | n+1, f, es, h => by
    let hh := (h 0)
    have h₀ : N.tail (es 0)=f 0 := hh.1
    have h₁ : N.head (es 0)=f (0 : Fin (n+1)).succ := hh.2
    have path := ofTuple N n (fun i => f i.succ) (fun i => es i.succ) (fun i =>
      ⟨by simpa only [Fin.castSucc_succ] using (h i.succ).1, (h i.succ).2⟩)
    exact reindex h₀ rfl (.cons (es 0) (reindex h₁.symm rfl path))

theorem prefix_at (w : Walk N s t) (x : V) (hx : x ∈ w.vertices) :
    ∃ p : Walk N s x, p.vertices.Sublist w.vertices ∧
      (x≠t → p.vertices.length < w.vertices.length) := by
  induction w with
  | nil a =>
    have h : x=a := by simpa [vertices] using hx
    subst x
    exact ⟨.nil _, List.Sublist.refl _, fun h => False.elim (h rfl)⟩
  | cons e w ih =>
    change x ∈ N.tail e :: w.vertices at hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ⟨.nil _, List.Sublist.cons_cons _ (List.nil_sublist _),
        fun _ => by
          have hp : 0 < w.vertices.length := by rw [vertices_length]; exact Nat.succ_pos _
          simpa [vertices] using hp⟩
    · obtain ⟨p,hp,hshort⟩ := ih h
      exact ⟨.cons e p, List.Sublist.cons_cons _ hp,
        fun hh => by simpa [vertices] using hshort hh⟩

theorem suffix_at (w : Walk N s t) (x : V) (hx : x ∈ w.vertices) :
    ∃ p : Walk N x t, p.vertices.Sublist w.vertices ∧
      (x≠s → p.vertices.length < w.vertices.length) := by
  induction w with
  | nil a =>
    have h : x=a := by simpa [vertices] using hx
    subst x
    exact ⟨.nil _, List.Sublist.refl _, fun h => False.elim (h rfl)⟩
  | cons e w ih =>
    change x ∈ N.tail e :: w.vertices at hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ⟨.cons e w,List.Sublist.refl _, fun h => False.elim (h rfl)⟩
    · obtain ⟨p,hp,_⟩ := ih h
      exact ⟨p,List.Sublist.cons _ hp,
        fun _ => by simpa [vertices] using Nat.lt_succ_of_le hp.length_le⟩

@[simp] theorem vertices_cast_start {s' : V} (h : s=s') (w : Walk N s t) :
    (h ▸ w : Walk N s' t).vertices = w.vertices := by cases h; rfl

@[simp] theorem vertices_cast_end {t' : V} (h : t=t') (w : Walk N s t) :
    (h ▸ w : Walk N s t').vertices = w.vertices := by cases h; rfl

theorem ofTuple_vertices (N : Network V E) (n : ℕ) (f : Fin (n+1) → V)
    (es : Fin n → E)
    (h : ∀ i, N.tail (es i)=f i.castSucc ∧ N.head (es i)=f i.succ) :
    (ofTuple N n f es h).vertices = List.ofFn f := by
  induction n with
  | zero => simp [ofTuple,vertices,List.ofFn_succ]
  | succ n ih =>
    let w := ofTuple N n (fun i => f i.succ) (fun i => es i.succ) (fun i =>
      ⟨by simpa only [Fin.castSucc_succ] using (h i.succ).1, (h i.succ).2⟩)
    have h₀ : N.tail (es 0)=f 0 := (h 0).1.trans (congrArg f Fin.castSucc_zero)
    change (reindex h₀ rfl (.cons (es 0) (reindex (h 0).2.symm rfl w))).vertices = _
    rw [reindex_vertices, vertices, reindex_vertices]
    have hw : w.vertices = List.ofFn (fun i : Fin (n+1) => f i.succ) := ih _ _ _
    rw [hw,h₀]
    exact List.ofFn_succ.symm


end Walk

namespace Split

variable {G : Graph V E}

theorem arc_joins (e : E × Bool) : G.Joins e.1 ((oriented G).tail e) ((oriented G).head e) := by
  rcases e with ⟨e,b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem walk_joins {s t : V} (w : UWalk G s t) (i : Fin w.length) :
    G.Joins (w.arcAt i).1 (w.vertexAt i.castSucc) (w.vertexAt i.succ) := by
  have h := arc_joins (G:=G) (w.arcAt i)
  rwa [w.arcAt_tail, w.arcAt_head] at h

private theorem edgeAt_injective {s t : V} (w : UWalk G s t) (hn : w.vertices.Nodup) :
    Function.Injective (fun i : Fin w.length => (w.arcAt i).1) := by
  intro i j h
  have wi := walk_joins w i
  have wj := walk_joins w j
  change (w.arcAt i).1 = (w.arcAt j).1 at h
  rw [← h] at wj
  rcases wi with a | a <;> rcases wj with b | b
  · have h' := congrArg Prod.fst (a.symm.trans b)
    have := w.vertexAt_injective hn h'
    exact Fin.ext (congrArg (fun x : Fin (w.length+1) => x.val) this)
  · have hi := w.vertexAt_injective hn (congrArg Prod.fst (a.symm.trans b))
    have hj := w.vertexAt_injective hn (congrArg Prod.snd (a.symm.trans b))
    have hi' := congrArg (fun x : Fin (w.length+1) => x.val) hi
    have hj' := congrArg (fun x : Fin (w.length+1) => x.val) hj
    change i.val=j.val+1 at hi'
    change i.val+1=j.val at hj'
    omega
  · have hi := w.vertexAt_injective hn (congrArg Prod.fst (a.symm.trans b))
    have hj := w.vertexAt_injective hn (congrArg Prod.snd (a.symm.trans b))
    have hi' := congrArg (fun x : Fin (w.length+1) => x.val) hi
    have hj' := congrArg (fun x : Fin (w.length+1) => x.val) hj
    change i.val+1=j.val at hi'
    change i.val=j.val+1 at hj'
    omega
  · have h' := congrArg Prod.snd (a.symm.trans b)
    have := w.vertexAt_injective hn h'
    exact Fin.ext (congrArg (fun x : Fin (w.length+1) => x.val) this)

def toGraphPath {s t : V} (w : UWalk G s t) (hn : w.vertices.Nodup) (h : s≠t) :
    G.Path s t where
  length := w.length
  positive := w.positive_of_ne h
  vertex := ⟨w.vertexAt,w.vertexAt_injective hn⟩
  edge := ⟨fun i => (w.arcAt i).1,edgeAt_injective w hn⟩
  first := w.vertexAt_first
  last := w.vertexAt_last
  adjacent := walk_joins w

theorem toGraphPath_vertex_mem {s t : V} (w : UWalk G s t) (hn : w.vertices.Nodup)
    (h : s≠t) (v : V) :
    (∃ i, (toGraphPath w hn h).vertex i=v) ↔ v ∈ w.vertices :=
  (w.mem_vertices_iff v).symm

section
variable [DecidableEq V]

def direction (G : Graph V E) (e : E) (s : V) : E × Bool :=
  (e, decide ((G.ends e).1 ≠ s))

theorem direction_endpoints {e : E} {s t : V} (h : G.Joins e s t) :
    (oriented G).tail (direction G e s) = s ∧ (oriented G).head (direction G e s) = t := by
  rcases h with ha | hb
  · simp [direction,oriented,ha]
  · by_cases h : s=t
    · simp [direction,oriented,hb,h]
    · have h' := Ne.symm h
      simp [direction,oriented,hb,h']

def ofGraphPath {s t : V} (p : G.Path s t) : UWalk G s t :=
  (Walk.ofTuple (oriented G) p.length p.vertex
     (fun i => direction G (p.edge i) (p.vertex i.castSucc))
     (fun i => direction_endpoints (p.adjacent i))).reindex p.first p.last

@[simp] theorem ofGraphPath_vertices {s t : V} (p : G.Path s t) :
    (ofGraphPath p).vertices = List.ofFn p.vertex := by
  rw [ofGraphPath,Walk.reindex_vertices,Walk.ofTuple_vertices]

def ConnectsWithout (G : Graph V E) (X : Finset V) (a b : V) : Prop :=
  (a=b ∧ a∉X) ∨ ∃ p : G.Path a b, ∀ i, p.vertex i ∉ X

theorem escape_of_deletion_connectivity {A B : Finset V} {q : ℕ}
    (hA : q≤A.card) (hB : q≤B.card)
    (hc : ∀ X : Finset V, X.card<q → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    Escape G A B q := by
  classical
  intro X hx
  have ha : ∃ a : A, (a : V)∉X := by
    by_contra hn
    have hsub : A ⊆ X := fun a hm => by by_contra hh; exact hn ⟨⟨a,hm⟩,hh⟩
    exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans' hA)) hx
  have hb : ∃ b : B, (b : V)∉X := by
    by_contra hn
    have hsub : B ⊆ X := fun b hm => by by_contra hh; exact hn ⟨⟨b,hm⟩,hh⟩
    exact (Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans' hB)) hx
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  rcases hc X hx a b ha hb with ⟨he,hna⟩ | ⟨p,hp⟩
  · let w : UWalk G (a : V) (b : V) := (Walk.nil (↑a : V)).reindex rfl he
    refine ⟨a,b,w,fun x hm => ?_⟩
    have hx : x=a := by simpa [w,Walk.vertices] using hm
    simpa [hx] using hna
  · refine ⟨a,b,ofGraphPath p, fun x hm => ?_⟩
    rw [ofGraphPath_vertices] at hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact hp i

variable {A B : Finset V}

def Clean (p : Exit G A B) : Prop :=
  ∀ v ∈ p.vertices, (v∈A → v=p.1) ∧ (v∈B → v=p.2.1)

/-- Trimming by shortest length among subwalks of the supplied vertex list. -/
theorem trim_exists (p : Exit G A B) :
    ∃ r : Exit G A B, r.vertices.Sublist p.vertices ∧ Clean r := by
  classical
  let Good n := ∃ r : Exit G A B, r.vertices.Sublist p.vertices ∧ r.vertices.length = n
  have hex : ∃ n, Good n := ⟨p.vertices.length,p,List.Sublist.refl _,rfl⟩
  obtain ⟨r,hsub,hlen⟩ := Nat.find_spec hex
  refine ⟨r,hsub,fun x hx => ⟨?_,?_⟩⟩
  · intro hm
    by_contra hne
    obtain ⟨w, hw, hshort⟩ := r.2.2.suffix_at x hx
    let rr : Exit G A B := ⟨⟨x,hm⟩,r.2.1,w⟩
    have hm' : Good rr.vertices.length := ⟨rr,hw.trans hsub,rfl⟩
    have hlo := Nat.find_min' hex hm'
    exact (Nat.not_lt_of_ge (hlen.trans_le hlo)) (hshort hne)
  · intro hm
    by_contra hne
    obtain ⟨w, hw, hshort⟩ := r.2.2.prefix_at x hx
    let rr : Exit G A B := ⟨r.1,⟨x,hm⟩,w⟩
    have hm' : Good rr.vertices.length := ⟨rr,hw.trans hsub,rfl⟩
    have hlo := Nat.find_min' hex hm'
    exact (Nat.not_lt_of_ge (hlen.trans_le hlo)) (hshort hne)

noncomputable def trim (p : Exit G A B) : Exit G A B := Classical.choose (trim_exists p)

theorem trim_sublist (p : Exit G A B) : (trim p).vertices.Sublist p.vertices :=
  (Classical.choose_spec (trim_exists p)).1

theorem trim_clean (p : Exit G A B) : Clean (trim p) :=
  (Classical.choose_spec (trim_exists p)).2

abbrev NativeExit (G : Graph V E) (A B : Finset V) :=
  Σ (a : A) (b : B), G.Path a b

def NativeExit.Uses (p : NativeExit G A B) (v : V) : Prop :=
  ∃ i, p.2.2.vertex i=v

/-- Clean disjoint native paths between disjoint terminal sets. -/
theorem native_paths_of_escape [Fintype V] [Fintype E] [DecidableEq E] {q : ℕ}
    (hAB : Disjoint A B) (h : Escape G A B q) :
    ∃ p : Fin q → NativeExit G A B,
      (∀ i v, (p i).2.2.Interior v → v∉A ∧ v∉B) ∧
      (∀ i j, i≠j → ∀ v, (p i).Uses v → ¬ (p j).Uses v) := by
  obtain ⟨ps,hq,hn,hd⟩ := exits_of_escape h
  let raw (i : Fin q) := ps.get (Fin.cast hq.symm i)
  let r (i : Fin q) := trim (raw i)
  have hn' (i : Fin q) : (r i).vertices.Nodup :=
    (trim_sublist (raw i)).nodup (hn _ (List.get_mem _ _))
  have hva (i : Fin q) : ((r i).1 : V) ≠ (r i).2.1 := by
    intro hh
    exact (Finset.disjoint_left.mp hAB) (r i).1.property
      (hh.symm ▸ (r i).2.1.property)
  let p (i : Fin q) : NativeExit G A B :=
    ⟨(r i).1, (r i).2.1, toGraphPath (r i).2.2 (hn' i) (hva i)⟩
  have hm (i : Fin q) (v : V) : (p i).Uses v ↔ v ∈ (r i).vertices :=
    toGraphPath_vertex_mem (r i).2.2 (hn' i) (hva i) v
  refine ⟨p,?_,?_⟩
  · intro i v hv
    obtain ⟨k,h₀,h₁,hv⟩ := hv
    have hu := (hm i v).mp ⟨k,hv⟩
    obtain ⟨ha,hb⟩ := trim_clean (raw i) v hu
    exact ⟨fun a => h₀ ((p i).2.2.vertex.injective (hv.trans ((ha a).trans (p i).2.2.first.symm))),
           fun b => h₁ ((p i).2.2.vertex.injective (hv.trans ((hb b).trans (p i).2.2.last.symm)))⟩
  · intro i j hij v hi hj
    have hi' := (trim_sublist (raw i)).subset ((hm i v).mp hi)
    have hj' := (trim_sublist (raw j)).subset ((hm j v).mp hj)
    by_cases hlt : i < j
    · have hlt' : Fin.cast hq.symm i < Fin.cast hq.symm j := hlt
      exact hd.rel_get_of_lt hlt' v hi' hj'
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      have hlt' : Fin.cast hq.symm j < Fin.cast hq.symm i := hji
      exact hd.rel_get_of_lt hlt' v hj' hi'

theorem native_paths_of_deletion_connectivity [Fintype V] [Fintype E] [DecidableEq E] {q : ℕ}
    (hAB : Disjoint A B) (hA : q≤A.card) (hB : q≤B.card)
    (hc : ∀ X : Finset V, X.card<q → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    ∃ p : Fin q → NativeExit G A B,
      (∀ i v, (p i).2.2.Interior v → v∉A ∧ v∉B) ∧
      (∀ i j, i≠j → ∀ v, (p i).Uses v → ¬ (p j).Uses v) :=
  native_paths_of_escape hAB (escape_of_deletion_connectivity hA hB hc)

#print axioms ofGraphPath_vertices
#print axioms toGraphPath
#print axioms trim_exists
#print axioms native_paths_of_escape
#print axioms native_paths_of_deletion_connectivity

end
end Split

end Kuratowski.UnitRouting
