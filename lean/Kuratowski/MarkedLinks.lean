import Kuratowski.MarkedRequests
import K5Local
import K33Local
import Kuratowski.CoreBudget

/-! Exterior links and the one-part payment relation. A payment must
retain its *entire* exterior trace, not just the two charged edges. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests LabelContraction
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}
variable {X : Subdivision k.graph G} {x y : V} {T R F : Finset E}

def Outside (X : Subdivision k.graph G) (P : G.Path x y) : Prop :=
  Disjoint X.edges P.edges ∧
  ∀ z, P.Interior z → ∀ j : k.Edge, ∀ i, (X.wire j).vertex i ≠ z

def Link (X : Subdivision k.graph G) (x y : V) (T : Finset E) : Prop :=
  ∃ P : G.Path x y, P.edges = T ∧ Outside X P

theorem Link.symm (h : Link X x y T) : Link X y x T := by
  obtain ⟨P,rfl,hd,hi⟩ := h
  exact ⟨P.reverse,P.reverse_edges,P.reverse_edges.symm ▸ hd,
    fun z hz => hi z ((P.reverse_interior z).mp hz)⟩

theorem Link.ne (h : Link X x y T) : x ≠ y := by
  obtain ⟨P,_⟩ := h
  exact P.endpoints_ne

theorem Link.disjoint (h : Link X x y T) : Disjoint X.edges T := by
  obtain ⟨P,rfl,hd,_⟩ := h
  exact hd

theorem Link.single (X : Subdivision k.graph G) (hG : G.Loopless) (e : E)
    (he : e ∉ X.edges) : Link X (G.ends e).1 (G.ends e).2 {e} := by
  refine ⟨G.oneEdge e (hG e),G.oneEdge_edges e (hG e),?_,
    fun z hz => (G.oneEdge_noInterior e (hG e) z hz).elim⟩
  rwa [G.oneEdge_edges,Finset.disjoint_singleton_right]

section
variable [Fintype V] [LinearOrder V] {C : Component X F} {chord : E → Prop}

omit [Fintype V] [LinearOrder V] in
theorem Link.of_piece (P : G.Path x y) (hs : P.edges ⊆ pieceEdges X F chord (.outside C))
    (hi : ∀ z, P.Interior z → BelongsTo X F C z) : Link X x y P.edges := by
  refine ⟨P,rfl,Finset.disjoint_left.mpr ?_,fun z hz j i heq =>
    no_core_in_component X F C ⟨j,i,heq⟩ (hi z hz)⟩
  intro e he hf
  obtain ⟨h,hh⟩ := (mem_piece _ _ _ _ _).mp (hs hf)
  rw [(own_core_iff X F chord ⟨e,h⟩).mpr he] at hh
  contradiction

variable {TD : TreeData (frame X F C).inside} {a : Foot X F C}

theorem Link.request (A : Allocation X F C TD a chord) (r : Request X F C TD a) :
    ∃ (s t : On X), Link X s.val t.val (A.trace r) := by
  obtain ⟨s,t,P,h,hs,hi⟩ := A.link r
  exact ⟨s,t,h ▸ Link.of_piece P hs hi⟩

theorem Link.outgoing (A : Allocation X F C TD a chord) (l : Outgoing X F C a) :
    Link X a.label.val l.val.val.label.val (A.trace (.inl l)) := by
  obtain ⟨P,h,hs,hi⟩ := A.oriented l
  exact h ▸ Link.of_piece P hs hi
end

def Keeps (G : Graph V E) (core T R : Finset E) : Prop :=
  ∃ S, IsKuratowski G S ∧ S \ core = T ∧ R ⊆ S

def KeepsTwo (G : Graph V E) (core T : Finset E) (e f : E) : Prop :=
  ∃ S U, IsKuratowski G S ∧ IsKuratowski G U ∧ S \ core = T ∧ U \ core = T ∧
    e∈S ∧ f∈U ∧ S≠U

theorem KeepsTwo.left {S : Finset E} {e f : E} (h : KeepsTwo G S T e f) :
    Keeps G S T {e} := by
  obtain ⟨A,_,ha,_,ht,_,he,_⟩ := h
  exact ⟨A,ha,ht,Finset.singleton_subset_iff.mpr he⟩

theorem KeepsTwo.swap {S : Finset E} {e f : E} (h : KeepsTwo G S T e f) :
    KeepsTwo G S T f e := by
  obtain ⟨A,B,ha,hb,ht,hu,he,hf,hn⟩ := h
  exact ⟨B,A,hb,ha,hu,ht,hf,he,hn.symm⟩

theorem Keeps.mono {S U : Finset E} (h : Keeps G S T U) (hu : R ⊆ U) : Keeps G S T R := by
  obtain ⟨A,ha,ht,hsub⟩ := h
  exact ⟨A,ha,ht,hu.trans hsub⟩

theorem Keeps.of_subdivision {S : Finset E} (B : Subdivision k.graph G)
    (hT : ∀ e, e∈B.edges ∧ e∉S ↔ e∈T) (hR : R ⊆ B.edges) : Keeps G S T R := by
  exact ⟨B.edges,⟨k,B,rfl⟩,Finset.ext fun e => Finset.mem_sdiff.trans (hT e),hR⟩

theorem KeepsTwo.of_subdivisions {k' : Kind} {S : Finset E} {e f : E}
    (A : Subdivision k.graph G) (B : Subdivision k'.graph G)
    (hA : ∀ a, a∈A.edges ∧ a∉S ↔ a∈T) (hB : ∀ a, a∈B.edges ∧ a∉S ↔ a∈T)
    (he : e ∈ A.edges) (hf : f ∈ B.edges) (hn : A.edges ≠ B.edges) :
    KeepsTwo G S T e f :=
  ⟨A.edges,B.edges,⟨k,A,rfl⟩,⟨k',B,rfl⟩,Finset.ext fun a => Finset.mem_sdiff.trans (hA a),
   Finset.ext fun a => Finset.mem_sdiff.trans (hB a),he,hf,hn⟩

def OnWire (X : Subdivision k.graph G) (j : k.Edge) (x : V) : Prop :=
  ∃ i, (X.wire j).vertex i = x

theorem OnWire.interior {j : k.Edge} (h : (X.wire j).Interior x) :
    OnWire X j x := by
  obtain ⟨i,_,_,hi⟩ := h
  exact ⟨i,hi⟩

theorem OnWire.node (X : Subdivision k.graph G) {j : k.Edge} {b : k.Vertex}
    (h : k.graph.Incident j b) : OnWire X j (X.branch b) := by
  rcases h with h|h
  · subst b; exact ⟨_,(X.wire j).first⟩
  · subst b; exact ⟨_,(X.wire j).last⟩

private theorem payment {core A B : Finset E} (D : Subdivision k.graph G)
    (hd : Disjoint core T) (he : D.edges = core \ A ∪ T) (h : A ⊆ B) :
    Keeps G core T (core \ B) := by
  apply Keeps.of_subdivision D
  · intro e
    rw [he,Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun ⟨hx,hy⟩ => hx.resolve_left (fun q => hy q.1),
      fun ht => ⟨Or.inr ht,Finset.disjoint_right.mp hd ht⟩⟩
  intro e he'
  rw [he]
  obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp he'
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,fun ha => hn (h ha)⟩)

private theorem localLt (X : Subdivision k.graph G) (j : k.Edge)
    {i r : Fin ((X.wire j).length+1)} (lt : i < r)
    (h : Link X ((X.wire j).vertex i) ((X.wire j).vertex r) T) :
    Keeps G X.edges T (X.edges \ (X.wire j).edges) := by
  obtain ⟨P,rfl,hd,hi⟩ := h
  cases k
  · obtain ⟨B,_,he⟩ := K5Local.replace_local X j i r lt P hd hi
    exact payment B hd he (K5Local.intervalEdges_sub X j i r)
  · obtain ⟨B,_,he⟩ := K33Local.replace_local X j i r lt P hd hi
    exact payment B hd he (K33Local.intervalEdges_sub X j i r)

theorem Link.one_wire (h : Link X x y T) {j : k.Edge} (hx : OnWire X j x)
    (hy : OnWire X j y) : Keeps G X.edges T (X.edges \ (X.wire j).edges) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  rcases lt_or_gt_of_ne (show i ≠ r from fun e => h.ne (congrArg _ e)) with lt|lt
  · exact localLt X j lt h
  · exact localLt X j lt h.symm

#print axioms Link.request
#print axioms Link.outgoing
#print axioms Link.one_wire
end
end Kuratowski.OnePart
