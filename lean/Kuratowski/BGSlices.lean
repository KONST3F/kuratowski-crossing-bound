import Kuratowski.BGOldEdge

namespace Kuratowski.UnitRouting.Stage

universe u v u' v'
open Split
variable {V : Type u} {E : Type v} {U : Type u'} {L : Type v'}

def subdividedUses {H : Graph U L} {G : Graph V E} (D : Subdivision H G) (v : V) : Prop :=
  (∃ a : U, D.branch a=v) ∨ ∃ j : L, (D.wire j).Interior v

theorem wire_vertex_is_used {H : Graph U L} {G : Graph V E} (D : Subdivision H G)
    (j : L) (i : Fin ((D.wire j).length+1)) :
    subdividedUses D ((D.wire j).vertex i) := by
  by_cases h₀ : i=0
  · subst i
    exact Or.inl ⟨_,(D.wire j).first.symm⟩
  by_cases h₁ : i=Fin.last (D.wire j).length
  · subst i
    exact Or.inl ⟨_,(D.wire j).last.symm⟩
  exact Or.inr ⟨j,i,h₀,h₁,rfl⟩

theorem incident_to_support_is_used [Fintype L] {H : Graph U L} {G : Graph V E}
    (D : Subdivision H G) {e : E} (he : e∈D.edges) {v : V} (hv : G.Incident e v) :
    subdividedUses D v := by
  obtain ⟨j,hj⟩ := (Subdivision.mem_edges D e).mp he
  obtain ⟨i,rfl⟩ := (D.wire j).incident_vertex hj hv
  exact wire_vertex_is_used D j i

private def intervalV {G : Graph V E} {s t : V} (p : G.Path s t)
    (a b : Fin (p.length+1)) (h : a.val<b.val) (i : Fin (b.val-a.val+1)) : Fin (p.length+1) :=
  ⟨a.val+i.val,by have hi := i.isLt; have hb := b.isLt; omega⟩
private def intervalE {G : Graph V E} {s t : V} (p : G.Path s t)
    (a b : Fin (p.length+1)) (h : a.val<b.val) (i : Fin (b.val-a.val)) : Fin p.length :=
  ⟨a.val+i.val,by have hi := i.isLt; have hb := b.isLt; omega⟩

def slice {G : Graph V E} {s t : V} (p : G.Path s t) (a b : Fin (p.length+1))
    (h : a.val<b.val) : G.Path (p.vertex a) (p.vertex b) where
  length := b.val-a.val
  positive := Nat.sub_pos_of_lt h
  vertex := ⟨fun i => p.vertex (intervalV p a b h i), by
    intro i j hh
    have hh' := p.vertex.injective hh
    have h' := congrArg (fun x : Fin (p.length+1) => x.val) hh'
    change a.val+i.val=a.val+j.val at h'
    exact Fin.ext (by omega)⟩
  edge := ⟨fun i => p.edge (intervalE p a b h i), by
    intro i j hh
    have hh' := p.edge.injective hh
    have h' := congrArg (fun x : Fin p.length => x.val) hh'
    change a.val+i.val=a.val+j.val at h'
    exact Fin.ext (by omega)⟩
  first := by
    apply congrArg p.vertex
    exact Fin.ext (by simp [intervalV])
  last := by
    apply congrArg p.vertex
    apply Fin.ext
    change a.val+(b.val-a.val)=b.val
    omega
  adjacent := fun i => by
    have h₀ : (intervalE p a b h i).castSucc=intervalV p a b h i.castSucc := Fin.ext rfl
    have h₁ : (intervalE p a b h i).succ=intervalV p a b h i.succ := Fin.ext (by
      change a.val+i.val+1=a.val+(i.val+1)
      omega)
    change G.Joins (p.edge (intervalE p a b h i))
      (p.vertex (intervalV p a b h i.castSucc)) (p.vertex (intervalV p a b h i.succ))
    rw [← h₀,← h₁]
    exact p.adjacent (intervalE p a b h i)

theorem slice_edges_iff {G : Graph V E} {s t : V} (p : G.Path s t)
    (a b : Fin (p.length+1)) (h : a.val<b.val) (e : E) :
    e∈(slice p a b h).edges ↔
      ∃ j : Fin p.length, a.val≤j.val ∧ j.val<b.val ∧ p.edge j=e := by
  rw [Graph.Path.mem_edges]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨intervalE p a b h i,?_,?_,hi⟩
    · change a.val≤a.val+i.val
      omega
    · have h' := i.isLt
      change i.val<b.val-a.val at h'
      change a.val+i.val<b.val
      omega
  · rintro ⟨j,ha,hb,hj⟩
    let i : Fin (slice p a b h).length := ⟨j.val-a.val,by change j.val-a.val<b.val-a.val; omega⟩
    have hi : intervalE p a b h i=j := by
      apply Fin.ext
      change a.val+(j.val-a.val)=j.val
      omega
    refine ⟨i,?_⟩
    change p.edge (intervalE p a b h i)=e
    rwa [hi]

theorem slice_interior_iff {G : Graph V E} {s t : V} (p : G.Path s t)
    (a b : Fin (p.length+1)) (h : a.val<b.val) (v : V) :
    (slice p a b h).Interior v ↔
      ∃ j : Fin (p.length+1), a.val<j.val ∧ j.val<b.val ∧ p.vertex j=v := by
  constructor
  · rintro ⟨i,h₀,h₁,hi⟩
    have h₀' : i.val≠0 := fun h => h₀ (Fin.ext h)
    have h₁' : i.val≠b.val-a.val := fun h => h₁ (Fin.ext h)
    have hi' := i.isLt
    change i.val<b.val-a.val+1 at hi'
    refine ⟨intervalV p a b h i,?_,?_,hi⟩
    · change a.val<a.val+i.val
      omega
    · change a.val+i.val<b.val
      omega
  · rintro ⟨j,ha,hb,hj⟩
    let i : Fin ((slice p a b h).length+1) := ⟨j.val-a.val,by
      change j.val-a.val<b.val-a.val+1
      omega⟩
    have hi : intervalV p a b h i=j := by
      apply Fin.ext
      change a.val+(j.val-a.val)=j.val
      omega
    refine ⟨i,?_,?_,?_⟩
    · intro he
      have hh := congrArg (fun k : Fin ((slice p a b h).length+1) => k.val) he
      change j.val-a.val=0 at hh
      omega
    · intro he
      have hh := congrArg (fun k : Fin ((slice p a b h).length+1) => k.val) he
      change j.val-a.val=b.val-a.val at hh
      omega
    · change p.vertex (intervalV p a b h i)=v
      rwa [hi]

def retarget {G : Graph V E} {s t a b : V} (p : G.Path s t) (ha : s=a) (hb : t=b) :
    G.Path a b where
  length := p.length
  positive := p.positive
  vertex := p.vertex
  edge := p.edge
  first := p.first.trans ha
  last := p.last.trans hb
  adjacent := p.adjacent

@[simp] theorem retarget_edges {G : Graph V E} {s t a b : V} (p : G.Path s t)
    (ha : s=a) (hb : t=b) : (retarget p ha hb).edges=p.edges := rfl
@[simp] theorem retarget_interior {G : Graph V E} {s t a b : V} (p : G.Path s t)
    (ha : s=a) (hb : t=b) (v : V) :
    (retarget p ha hb).Interior v ↔ p.Interior v := Iff.rfl

def leftHalf {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : k.val>0) : G.Path s (p.vertex k) :=
  retarget (slice p 0 k hk) p.first rfl
def rightHalf {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : k.val<p.length) : G.Path (p.vertex k) t :=
  retarget (slice p k (Fin.last p.length) hk) rfl p.last

theorem leftHalf_edges_iff {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : 0<k.val) (e : E) :
    e∈(leftHalf p k hk).edges ↔ ∃ j : Fin p.length, 0≤j.val ∧ j.val<k.val ∧ p.edge j=e :=
  slice_edges_iff p 0 k hk e

theorem rightHalf_edges_iff {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : k.val<p.length) (e : E) :
    e∈(rightHalf p k hk).edges ↔ ∃ j : Fin p.length, k.val≤j.val ∧ j.val<p.length ∧ p.edge j=e :=
  slice_edges_iff p k (Fin.last p.length) hk e

theorem halves_cover_edges [DecidableEq E] {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk₀ : 0<k.val) (hk₁ : k.val<p.length) :
    (leftHalf p k hk₀).edges ∪ (rightHalf p k hk₁).edges=p.edges := by
  ext e
  rw [Finset.mem_union,leftHalf_edges_iff,rightHalf_edges_iff,p.mem_edges]
  constructor
  · rintro (⟨j,_,_,hj⟩ | ⟨j,_,_,hj⟩) <;> exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    by_cases h : j.val<k.val
    · exact Or.inl ⟨j,Nat.zero_le _,h,hj⟩
    · exact Or.inr ⟨j,Nat.le_of_not_gt h,j.isLt,hj⟩

theorem halves_edge_disjoint [DecidableEq E] {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk₀ : 0<k.val) (hk₁ : k.val<p.length) :
    Disjoint (leftHalf p k hk₀).edges (rightHalf p k hk₁).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  rw [leftHalf_edges_iff] at he
  rw [rightHalf_edges_iff] at hf
  obtain ⟨i,_,hi,he⟩ := he
  obtain ⟨j,hj,_,hf⟩ := hf
  have hh := p.edge.injective (he.trans hf.symm)
  exact (Nat.not_lt_of_ge (hh.symm ▸ hj)) hi

theorem leftHalf_interior {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : 0<k.val) (v : V) :
    (leftHalf p k hk).Interior v →
      ∃ j : Fin (p.length+1), 0<j.val ∧ j.val<k.val ∧ p.vertex j=v :=
  (slice_interior_iff p 0 k hk v).mp

theorem rightHalf_interior {G : Graph V E} {s t : V} (p : G.Path s t)
    (k : Fin (p.length+1)) (hk : k.val<p.length) (v : V) :
    (rightHalf p k hk).Interior v →
      ∃ j : Fin (p.length+1), k.val<j.val ∧ j.val<p.length ∧ p.vertex j=v :=
  (slice_interior_iff p k (Fin.last p.length) hk v).mp

#print axioms halves_cover_edges
#print axioms halves_edge_disjoint

end Kuratowski.UnitRouting.Stage
