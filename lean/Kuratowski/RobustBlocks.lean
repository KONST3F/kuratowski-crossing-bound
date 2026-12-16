import Kuratowski.BinarySimpleCycles
namespace Kuratowski.Graph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} (G : Graph V E)

def directPath {s t : V} (e : E) (h : G.Joins e s t) (hne : s≠t) : G.Path s t :=
  let rank := fun u : V => if u=s then 0 else 1
  let R : G.Ramp rank s t := .cons e h (by simp [rank,Ne.symm hne]) (.nil _)
  R.toPath hne

theorem directPath_one {s t : V} (e : E) (h : G.Joins e s t) (hne : s≠t) :
    (G.directPath e h hne).length=1 := rfl

theorem directPath_edges {s t : V} (e : E) (h : G.Joins e s t) (hne : s≠t) :
    (G.directPath e h hne).edges = {e} := by
  unfold directPath
  rw [Ramp.path_edges]
  exact Ramp.one_support _ _ _

/-- Connectivity in an induced vertex region. Endpoints also lie in the region. -/
def ReachesIn (A : Set V) (x y : V) : Prop :=
  (x=y ∧ x∈A) ∨ ∃ P : G.Path x y, ∀ i, P.vertex i∈A

theorem reachesIn_refl {A : Set V} {x : V} (h : x∈A) : G.ReachesIn A x x := Or.inl ⟨rfl,h⟩

theorem reachesIn_mono {A B : Set V} {x y : V} (h : G.ReachesIn A x y) (hAB : A⊆B) :
    G.ReachesIn B x y := by
  rcases h with ⟨rfl,hx⟩|⟨P,hP⟩
  · exact Or.inl ⟨rfl,hAB hx⟩
  · exact Or.inr ⟨P,fun i => hAB (hP i)⟩

theorem reachesIn_mem {A : Set V} {x y : V} (h : G.ReachesIn A x y) : x∈A ∧ y∈A := by
  rcases h with ⟨rfl,hx⟩|⟨P,hP⟩
  · exact ⟨hx,hx⟩
  · exact ⟨P.first ▸ hP 0,P.last ▸ hP (Fin.last P.length)⟩

theorem reachesIn_symm {A : Set V} {x y : V} (h : G.ReachesIn A x y) : G.ReachesIn A y x := by
  rcases h with ⟨rfl,hx⟩|⟨P,hP⟩
  · exact Or.inl ⟨rfl,hx⟩
  · exact Or.inr ⟨P.reverse,P.good_reverse _ hP⟩

theorem reachesIn_trans (hG : G.Loopless) {A : Set V} {x y z : V}
    (h : G.ReachesIn A x y) (h' : G.ReachesIn A y z) : G.ReachesIn A x z := by
  rcases h with ⟨rfl,_⟩|⟨P,hP⟩
  · exact h'
  rcases h' with ⟨rfl,_⟩|⟨Q,hQ⟩
  · exact Or.inr ⟨P,hP⟩
  by_cases hn : x=z
  · exact Or.inl ⟨hn,P.first ▸ hP 0⟩
  · exact Or.inr (Path.between_of_common_end hG P Q.reverse hn _ hP (Q.good_reverse _ hQ))

def Clean (A : Set V) (kill : Option V) : Set V := {x | x∈A ∧ some x≠kill}

/-- Robust means connectivity after deleting at most one vertex, in the induced
region. An edge on two vertices counts, as required for bridge blocks. -/
def Robust (A : Set V) : Prop :=
  ∀ (kill : Option V) (x y : V), x∈Clean A kill → y∈Clean A kill → G.ReachesIn (Clean A kill) x y

theorem clean_mono {A B : Set V} (h : A⊆B) (kill : Option V) :
    Clean A kill ⊆ Clean B kill := fun _ hx => ⟨h hx.1,hx.2⟩

theorem robust_edge (e : E) (_hG : G.Loopless) :
    G.Robust ({(G.ends e).1,(G.ends e).2} : Set V) := by
  intro kill x y hx hy
  by_cases hh : x=y
  · exact Or.inl ⟨hh,hx⟩
  have hx' : x=(G.ends e).1 ∨ x=(G.ends e).2 := by simpa using hx.1
  have hy' : y=(G.ends e).1 ∨ y=(G.ends e).2 := by simpa using hy.1
  have hJ : G.Joins e x y := by
    rcases hx' with h|h <;> rcases hy' with h'|h'
    · exact (hh (h.trans h'.symm)).elim
    · exact Or.inl (Prod.ext h.symm h'.symm)
    · exact Or.inr (Prod.ext h'.symm h.symm)
    · exact (hh (h.trans h'.symm)).elim
  let P := G.directPath e hJ hh
  have hn : P.length=1 := directPath_one G e hJ hh
  refine Or.inr ⟨P,?_⟩
  intro i
  have hi := i.isLt
  by_cases hz : i.val=0
  · rwa [show i=0 from Fin.ext hz,P.first]
  have he : i=Fin.last P.length := by apply Fin.ext; change i.val=P.length; omega
  rwa [he,P.last]

theorem robust_union (hG : G.Loopless) {A B : Set V}
    (hA : G.Robust A) (hB : G.Robust B) {a b : V} (hab : a≠b)
    (ha : a∈A∩B) (hb : b∈A∩B) : G.Robust (A∪B) := by
  intro kill x y hx hy
  obtain ⟨r,hrA,hrB,hr⟩ : ∃ r : V, r∈A ∧ r∈B ∧ some r≠kill := by
    by_cases h : some a=kill
    · exact ⟨b,hb.1,hb.2,fun hh => hab (Option.some.inj (h.trans hh.symm))⟩
    · exact ⟨a,ha.1,ha.2,h⟩
  have inclA : Clean A kill ⊆ Clean (A∪B) kill := clean_mono (by intro x hh; exact Or.inl hh) _
  have inclB : Clean B kill ⊆ Clean (A∪B) kill := clean_mono (by intro x hh; exact Or.inr hh) _
  have hh (z : V) (hz : z∈Clean (A∪B) kill) : G.ReachesIn (Clean (A∪B) kill) z r := by
    rcases hz.1 with h|h
    · exact G.reachesIn_mono (hA kill z r ⟨h,hz.2⟩ ⟨hrA,hr⟩) inclA
    · exact G.reachesIn_mono (hB kill z r ⟨h,hz.2⟩ ⟨hrB,hr⟩) inclB
  exact G.reachesIn_trans hG (hh x hx) (G.reachesIn_symm (hh y hy))

namespace Path
variable {G} {s t : V} (P : G.Path s t)

def vertexSet : Set V := {x | P.Visits x}

theorem prefixReach (g : Set V) (i : Fin (P.length+1))
    (h : ∀ j : Fin (P.length+1), j ≤ i → P.vertex j∈g) :
    G.ReachesIn g (P.vertex i) s := by
  by_cases hi : i=0
  · exact Or.inl ⟨hi ▸ P.first,h i le_rfl⟩
  have hi : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  let R := (P.segment 0 i hi).adjust P.first rfl
  have hR : ∀ k, R.vertex k∈g := by
    apply Path.good_adjust
    intro k
    obtain ⟨j,_,hj,hx⟩ := P.segment_vertex 0 i hi k
    exact hx ▸ h j hj
  exact Or.inr ⟨R.reverse,R.good_reverse _ hR⟩

theorem suffixReach (g : Set V) (i : Fin (P.length+1))
    (h : ∀ j : Fin (P.length+1), i ≤ j → P.vertex j∈g) :
    G.ReachesIn g (P.vertex i) t := by
  by_cases hi : i=Fin.last P.length
  · exact Or.inl ⟨hi ▸ P.last,h i le_rfl⟩
  have hi : i < Fin.last P.length := lt_of_le_of_ne (Fin.le_last _) hi
  let R := (P.segment i (Fin.last P.length) hi).adjust rfl P.last
  have hR : ∀ k, R.vertex k∈g := by
    apply Path.good_adjust
    intro k
    obtain ⟨j,hj,_,hx⟩ := P.segment_vertex i (Fin.last P.length) hi k
    exact hx ▸ h j hj
  exact Or.inr ⟨R,hR⟩

end Path

/-- Adjoining a path with both ends in a robust region preserves robustness,
whether or not the path happens to meet the old region elsewhere. -/
theorem robust_add_path (hG : G.Loopless) {A : Set V} (hA : G.Robust A)
    {s t : V} (P : G.Path s t) (hs : s∈A) (ht : t∈A) :
    G.Robust (A ∪ P.vertexSet) := by
  intro kill x y hx hy
  let B := Clean (A ∪ P.vertexSet) kill
  have inclA : Clean A kill ⊆ B := clean_mono (by intro x hh; exact Or.inl hh) _
  have hToA (u : V) (hu : u∈B) : ∃ r∈Clean A kill,G.ReachesIn B u r := by
    rcases hu.1 with h|h
    · exact ⟨u,⟨h,hu.2⟩,G.reachesIn_refl hu⟩
    · obtain ⟨i,rfl⟩ := h
      by_cases hbad : ∃ j : Fin (P.length+1), j ≤ i ∧ some (P.vertex j)=kill
      · obtain ⟨j,hji,hkill⟩ := hbad
        have hclean (k : Fin (P.length+1)) (hk : i ≤ k) : P.vertex k∈B := by
          refine ⟨Or.inr ⟨k,rfl⟩,?_⟩
          intro h
          have he := P.vertex.injective (Option.some.inj (h.trans hkill.symm))
          have hki : k=i := le_antisymm (he ▸ hji) hk
          exact hu.2 (hki ▸ h)
        have hreach := P.suffixReach B i hclean
        exact ⟨t,⟨ht,(G.reachesIn_mem hreach).2.2⟩,hreach⟩
      · have hclean (k : Fin (P.length+1)) (hk : k ≤ i) : P.vertex k∈B :=
          ⟨Or.inr ⟨k,rfl⟩,fun h => hbad ⟨k,hk,h⟩⟩
        have hreach := P.prefixReach B i hclean
        exact ⟨s,⟨hs,(G.reachesIn_mem hreach).2.2⟩,hreach⟩
  obtain ⟨a,ha,hxa⟩ := hToA x hx
  obtain ⟨b,hb,hyb⟩ := hToA y hy
  exact G.reachesIn_trans hG (G.reachesIn_trans hG hxa
    (G.reachesIn_mono (hA kill a b ha hb) inclA)) (G.reachesIn_symm hyb)

theorem robust_cycle_vertices (hG : G.Loopless) (f : E)
    (P : G.Path (G.ends f).1 (G.ends f).2) : G.Robust P.vertexSet := by
  have h := G.robust_add_path hG (G.robust_edge f hG) P (Or.inl rfl) (Or.inr rfl)
  have he : ({(G.ends f).1,(G.ends f).2} : Set V) ∪ P.vertexSet = P.vertexSet := by
    apply Set.union_eq_right.mpr
    intro x hx
    rcases hx with rfl|rfl
    · exact P.visits_first
    · exact P.visits_last
  rwa [he] at h

/-- A maximal induced robust region, with no cycle- or rank-spanning hypotheses. -/
structure VertexBlock (B : Finset V) : Prop where
  robust : G.Robust (B : Set V)
  maximal : ∀ D : Finset V, G.Robust (D : Set V) → B⊆D → D=B

theorem exists_block [Fintype V] (A : Finset V) (hA : G.Robust (A : Set V)) :
    ∃ B : Finset V, G.VertexBlock B ∧ A⊆B := by
  let S : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
    (fun B => G.Robust (B : Set V) ∧ A⊆B)
  have hS : S.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,fun _ h => h⟩⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hh := (Finset.mem_filter.mp hB).2
  refine ⟨B,⟨hh.1,?_⟩,hh.2⟩
  intro D hD hBD
  have hd : D∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD,hh.2.trans hBD⟩
  exact (Finset.eq_of_subset_of_card_le hBD (hmax _ hd)).symm

theorem block_containing_edge [Fintype V] (f : E) (hG : G.Loopless) :
    ∃ B : Finset V,G.VertexBlock B ∧ (G.ends f).1∈B ∧ (G.ends f).2∈B := by
  have h : G.Robust (({(G.ends f).1,(G.ends f).2} : Finset V) : Set V) := by
    simpa using G.robust_edge f hG
  obtain ⟨B,hB,h⟩ := G.exists_block _ h
  exact ⟨B,hB,h (by simp),h (by simp)⟩

theorem block_containing_cycle [Fintype V] (hG : G.Loopless) (f : E)
    (P : G.Path (G.ends f).1 (G.ends f).2) :
    ∃ B : Finset V,G.VertexBlock B ∧ P.vertexSet ⊆ (B : Set V) := by
  let A : Finset V := Finset.univ.map P.vertex
  have h : (A : Set V) = P.vertexSet := by ext x; simp [A,Path.vertexSet,Path.Visits]
  obtain ⟨B,hB,hAB⟩ := G.exists_block A (h.symm ▸ G.robust_cycle_vertices hG f P)
  refine ⟨B,hB,?_⟩
  intro x hx
  have hx' : x∈(A : Set V) := h.symm ▸ hx
  exact hAB hx'

theorem blocks_eq_of_two_common (hG : G.Loopless) {A B : Finset V}
    (hA : G.VertexBlock A) (hB : G.VertexBlock B)
    {x y : V} (hne : x≠y) (hxA : x∈A) (hxB : x∈B) (hyA : y∈A) (hyB : y∈B) : A=B := by
  have hR : G.Robust ((A∪B : Finset V) : Set V) := by
    rw [Finset.coe_union]
    exact G.robust_union hG hA.robust hB.robust hne ⟨hxA,hxB⟩ ⟨hyA,hyB⟩
  have ha := hA.maximal _ hR Finset.subset_union_left
  have hb := hB.maximal _ hR Finset.subset_union_right
  exact ha.symm.trans hb

def outsideBlock (B : Finset V) : Set E :=
  {e | ¬ ((G.ends e).1∈B ∧ (G.ends e).2∈B)}

theorem no_outer_path_between_block_vertices (hG : G.Loopless) {B : Finset V} (hB : G.VertexBlock B)
    {x y : V} (hx : x∈B) (hy : y∈B) (_hne : x≠y)
    (P : (G.restrictEdges (G.outsideBlock B)).Path x y) : False := by
  let Q := P.forgetEdges
  let A : Finset V := Finset.univ.map Q.vertex
  have hA : (A : Set V) = Q.vertexSet := by ext x; simp [A,Path.vertexSet,Path.Visits]
  have hR : G.Robust ((B∪A : Finset V) : Set V) := by
    rw [Finset.coe_union,hA]
    exact G.robust_add_path hG hB.robust Q hx hy
  have hsub : A⊆B := fun _ h => (hB.maximal _ hR Finset.subset_union_left) ▸ Finset.mem_union_right B h
  let i : Fin P.length := ⟨0,P.positive⟩
  let e := (P.edge i).val
  have h1 : P.vertex i.castSucc∈B := hsub (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  have h2 : P.vertex i.succ∈B := hsub (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  have he : G.Joins e (P.vertex i.castSucc) (P.vertex i.succ) := P.adjacent i
  have hout : e∈G.outsideBlock B := (P.edge i).property
  rcases he with he|he
  · exact hout ⟨(congrArg Prod.fst he).symm ▸ h1,(congrArg Prod.snd he).symm ▸ h2⟩
  · exact hout ⟨(congrArg Prod.fst he).symm ▸ h2,(congrArg Prod.snd he).symm ▸ h1⟩

theorem reached_symm {x y : V} (h : G.Reached x y) : G.Reached y x := by
  by_cases hh : x=y
  · exact hh ▸ G.reached_refl x
  · obtain ⟨P⟩ := G.reached_path h hh
    exact G.reached_of_path P.reverse

theorem reachable_unique_block (hG : G.Loopless) {B : Finset V} (hB : G.VertexBlock B)
    {u x y : V} (hx : x∈B) (hy : y∈B)
    (hux : (G.restrictEdges (G.outsideBlock B)).Reached u x)
    (huy : (G.restrictEdges (G.outsideBlock B)).Reached u y) : x=y := by
  by_contra hn
  let K := G.restrictEdges (G.outsideBlock B)
  obtain ⟨P⟩ := K.reached_path (K.reached_trans (K.reached_symm hux) huy) hn
  exact G.no_outer_path_between_block_vertices hG hB hx hy hn P

theorem outside_edge_from_one_endpoint {B : Finset V} {e : E} {x y : V}
    (h : G.Joins e x y) (hx : x∉B) : e∈G.outsideBlock B := by
  intro hB
  rcases h with h|h
  · have hh : (G.ends e).1=x := congrArg Prod.fst h
    exact hx (hh ▸ hB.1)
  · have hh : (G.ends e).2=x := congrArg Prod.snd h
    exact hx (hh ▸ hB.2)

theorem reaches_first_block_gate {B : Finset V} (hB : B.Nonempty)
    (hG : ∀ x y, x≠y → Nonempty (G.Path x y)) (u : V) :
    ∃ v∈B,(G.restrictEdges (G.outsideBlock B)).Reached u v := by
  by_cases hu : u∈B
  · exact ⟨u,hu,(G.restrictEdges (G.outsideBlock B)).reached_refl u⟩
  obtain ⟨x,hx⟩ := hB
  have hux : u≠x := fun h => hu (h.symm ▸ hx)
  obtain ⟨P⟩ := hG u x hux
  let i := P.firstHit B hx
  have h₀ : 0 < i := P.firstHit_pos B hx hu
  let Q := (P.segment 0 i h₀).adjust P.first rfl
  have hQ (e : E) (he : e∈Q.edges) : e∈G.outsideBlock B := by
    rw [show Q.edges = (P.segment 0 i h₀).edges from Path.adjust_edges _ _ _] at he
    obtain ⟨k,hk⟩ := ((P.segment 0 i h₀).mem_edges e).mp he
    have hh := (P.segment 0 i h₀).adjacent k
    rw [hk] at hh
    have hk' : Ramp.segV P 0 i k.castSucc < i := by
      have hh := k.isLt
      change k.val < i.val-0 at hh
      change 0+k.val < i.val
      omega
    exact G.outside_edge_from_one_endpoint hh (P.before_firstHit B hx hk')
  exact ⟨P.vertex i,P.firstHit_mem B hx,(G.restrictEdges (G.outsideBlock B)).reached_of_path
    (Q.restrictNative hQ)⟩

/-- The gate of a vertex is the unique block vertex it can reach outside the
block's induced edge set. -/
structure GateSystem (B : Finset V) where
  gate : V → V
  belongs : ∀ u, gate u∈B
  connects : ∀ u,(G.restrictEdges (G.outsideBlock B)).Reached u (gate u)
  unique : ∀ u v, v∈B → (G.restrictEdges (G.outsideBlock B)).Reached u v → gate u=v

def blockGates (hG : G.Loopless) (conn : ∀ x y, x≠y → Nonempty (G.Path x y))
    {B : Finset V} (hB : G.VertexBlock B) (hN : B.Nonempty) : G.GateSystem B where
  gate u := Classical.choose (G.reaches_first_block_gate hN conn u)
  belongs u := (Classical.choose_spec (G.reaches_first_block_gate hN conn u)).1
  connects u := (Classical.choose_spec (G.reaches_first_block_gate hN conn u)).2
  unique u _v hv hr := G.reachable_unique_block hG hB
    ((Classical.choose_spec (G.reaches_first_block_gate hN conn u)).1) hv
    ((Classical.choose_spec (G.reaches_first_block_gate hN conn u)).2) hr

namespace GateSystem
variable {G} {B : Finset V} (K : G.GateSystem B)

theorem fixes {u : V} (hu : u∈B) : K.gate u=u :=
  K.unique u u hu ((G.restrictEdges (G.outsideBlock B)).reached_refl u)

theorem eq_of_connect {u v : V} (h : (G.restrictEdges (G.outsideBlock B)).Reached u v) :
    K.gate u=K.gate v :=
  K.unique u _ (K.belongs _) ((G.restrictEdges (G.outsideBlock B)).reached_trans h (K.connects _))

theorem eq_of_outside {e : E} {x y : V} (he : e∈G.outsideBlock B) (h : G.Joins e x y) :
    K.gate x=K.gate y :=
  K.eq_of_connect ((G.restrictEdges (G.outsideBlock B)).reached_step (e:=⟨e,he⟩) h)

theorem passes_gate [Fintype V] {x y : V} (P : G.Path x y) (hn : K.gate x ≠ K.gate y) :
    P.Visits (K.gate y) := by
  let S : Finset V := Finset.univ.filter (fun v => K.gate v=K.gate y)
  have hy : y∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hx : x∉S := fun hh => hn (Finset.mem_filter.mp hh).2
  let h := P.firstHit S hy
  have hp : 0 < h := P.firstHit_pos S hy hx
  have hp' : 0 < h.val := hp
  let i : Fin P.length := ⟨h.val-1,by omega⟩
  have hi : i.succ=h := Fin.ext (by change h.val-1+1=h.val; omega)
  have hi' : i.castSucc < h := by change h.val-1 < h.val; omega
  have hnot := P.before_firstHit S hy hi'
  have hmem : P.vertex h∈S := P.firstHit_mem S hy
  have hmem' : P.vertex i.succ∈S := hi.symm ▸ hmem
  have hex : K.gate (P.vertex i.succ)=K.gate y := (Finset.mem_filter.mp hmem').2
  have he1 : ¬ (P.edge i)∈G.outsideBlock B := by
    intro he
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(K.eq_of_outside he (P.adjacent i)).trans hex⟩)
  have he : (G.ends (P.edge i)).1∈B ∧ (G.ends (P.edge i)).2∈B := not_not.mp he1
  have hh : P.vertex i.succ∈B := by
    rcases (P.adjacent i).incident_right with hh|hh
    · exact hh ▸ he.1
    · exact hh ▸ he.2
  exact ⟨i.succ,(K.fixes hh).symm.trans hex⟩

theorem fiber_route (u : V) :
    G.ReachesIn {x | K.gate x=K.gate u} u (K.gate u) := by
  by_cases hn : u=K.gate u
  · exact Or.inl ⟨hn,rfl⟩
  obtain ⟨P⟩ := (G.restrictEdges (G.outsideBlock B)).reached_path (K.connects u) hn
  refine Or.inr ⟨P.forgetEdges,?_⟩
  intro i
  change Fin (P.length+1) at i
  have hi : (G.restrictEdges (G.outsideBlock B)).Reached u (P.vertex i) := by
    by_cases hz : i=0
    · rw [hz,P.first]
      exact (G.restrictEdges (G.outsideBlock B)).reached_refl u
    · let Q := (P.segment 0 i (Fin.pos_iff_ne_zero.mpr hz)).adjust P.first rfl
      exact (G.restrictEdges (G.outsideBlock B)).reached_of_path Q
  exact (K.eq_of_connect hi).symm

end GateSystem

abbrev InducedEdge (B : Finset V) := {e : E // (G.ends e).1∈B ∧ (G.ends e).2∈B}

def induced (B : Finset V) : Graph B (G.InducedEdge B) where
  ends e := (⟨(G.ends e.val).1,e.property.1⟩,⟨(G.ends e.val).2,e.property.2⟩)

namespace Path
variable {G} {B : Finset V} {s t : V} {a b : B}

def inducedPath (P : G.Path a.val b.val) (hP : ∀ i, P.vertex i∈B) : (G.induced B).Path a b where
  length := P.length
  positive := P.positive
  vertex := ⟨fun i => ⟨P.vertex i,hP i⟩,fun _ _ h => P.vertex.injective (congrArg Subtype.val h)⟩
  edge := ⟨fun i => ⟨P.edge i,by
    rcases P.adjacent i with h|h
    · exact ⟨(congrArg Prod.fst h).symm ▸ hP i.castSucc,(congrArg Prod.snd h).symm ▸ hP i.succ⟩
    · exact ⟨(congrArg Prod.fst h).symm ▸ hP i.succ,(congrArg Prod.snd h).symm ▸ hP i.castSucc⟩⟩,
    fun _ _ h => P.edge.injective (congrArg Subtype.val h)⟩
  first := Subtype.ext P.first
  last := Subtype.ext P.last
  adjacent := fun i => by
    rcases P.adjacent i with h|h
    · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
    · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

def uninducePath (P : (G.induced B).Path a b) : G.Path a.val b.val where
  length := P.length
  positive := P.positive
  vertex := P.vertex.trans (Function.Embedding.subtype _)
  edge := P.edge.trans (Function.Embedding.subtype _)
  first := congrArg Subtype.val P.first
  last := congrArg Subtype.val P.last
  adjacent := fun i => by
    rcases P.adjacent i with h|h
    · exact Or.inl (Prod.ext (congrArg (fun x : B × B => x.1.val) h)
        (congrArg (fun x : B × B => x.2.val) h))
    · exact Or.inr (Prod.ext (congrArg (fun x : B × B => x.1.val) h)
        (congrArg (fun x : B × B => x.2.val) h))

theorem uninducePath_edges (P : (G.induced B).Path a b) :
    P.uninducePath.edges = P.edges.map (Function.Embedding.subtype _) := by
  change Finset.univ.map (P.edge.trans (Function.Embedding.subtype _)) = _
  rw [Path.edges,Finset.map_map]

end Path

theorem induced_loopless (hG : G.Loopless) (B : Finset V) : (G.induced B).Loopless :=
  fun e h => hG e.val (congrArg Subtype.val h)

theorem induced_vertexConnection {B : Finset V} (h : G.Robust (B : Set V)) :
    OpenEar.VertexConnection (G.induced B) := by
  constructor
  · intro a b hab
    have hab' : a.val≠b.val := fun h => hab (Subtype.ext h)
    rcases h none a b ⟨a.property,by simp⟩ ⟨b.property,by simp⟩ with ⟨hh,_⟩|⟨P,hP⟩
    · exact (hab' hh).elim
    · exact ⟨P.inducedPath (fun i => (hP i).1)⟩
  · intro c a b hab hac hbc
    have hab' : a.val≠b.val := fun h => hab (Subtype.ext h)
    have ha : some a.val ≠ some c.val := fun h => hac (Subtype.ext (Option.some.inj h))
    have hb : some b.val ≠ some c.val := fun h => hbc (Subtype.ext (Option.some.inj h))
    rcases h (some c.val) a b ⟨a.property,ha⟩ ⟨b.property,hb⟩ with ⟨hh,_⟩|⟨P,hP⟩
    · exact (hab' hh).elim
    · exact ⟨P.inducedPath (fun i => (hP i).1),fun i hi => (hP i).2
        (congrArg (fun x : B => some x.val) hi)⟩

/-- The native in-block path through a prescribed edge, including the bridge
block with two vertices. -/
theorem through_block_edge [Fintype V] [Fintype E] {B : Finset V}
    (hB : G.Robust (B : Set V)) (hG : G.Loopless)
    (f : E) (hf₀ : (G.ends f).1∈B) (hf₁ : (G.ends f).2∈B)
    {x y : V} (hx : x∈B) (hy : y∈B) (hxy : x≠y) :
    ∃ P : G.Path x y, f∈P.edges ∧ ∀ i,P.vertex i∈B := by
  let H := G.induced B
  let g : G.InducedEdge B := ⟨f,hf₀,hf₁⟩
  let xa : B := ⟨x,hx⟩
  let ya : B := ⟨y,hy⟩
  have hG' := G.induced_loopless hG B
  have hV := G.induced_vertexConnection hB
  have hxy' : xa≠ya := fun h => hxy (congrArg Subtype.val h)
  by_cases hthird : ∃ w : B,w≠(H.ends g).1 ∧ w≠(H.ends g).2
  · obtain ⟨w,hw₁,hw₂⟩ := hthird
    obtain ⟨Q,hQ⟩ := OpenEar.root_alternate_of_third g hG' hV w hw₁ hw₂
    obtain ⟨P,hP⟩ := OpenEar.through_edge_between hG' hV g Q hQ xa ya hxy'
    refine ⟨P.uninducePath,?_,fun i => (P.vertex i).property⟩
    rw [Path.uninducePath_edges]
    exact Finset.mem_map.mpr ⟨g,hP,rfl⟩
  · have hh (u : B) : u=(H.ends g).1 ∨ u=(H.ends g).2 := by
      by_contra hn
      exact hthird ⟨u,fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
    have hj : G.Joins f x y := by
      rcases hh xa with h|h <;> rcases hh ya with h'|h'
      · exact (hxy (congrArg Subtype.val (h.trans h'.symm))).elim
      · exact Or.inl (Prod.ext (congrArg Subtype.val h.symm) (congrArg Subtype.val h'.symm))
      · exact Or.inr (Prod.ext (congrArg Subtype.val h'.symm) (congrArg Subtype.val h.symm))
      · exact (hxy (congrArg Subtype.val (h.trans h'.symm))).elim
    let P := G.directPath f hj hxy
    refine ⟨P,by rw [G.directPath_edges]; simp,?_⟩
    intro i
    have hi := i.isLt
    have hp : P.length=1 := G.directPath_one f hj hxy
    have h : i=0 ∨ i=Fin.last P.length := by
      by_cases hh : i.val=0
      · exact Or.inl (Fin.ext hh)
      · exact Or.inr (Fin.ext (by change i.val=P.length; omega))
    rcases h with rfl|he
    · exact P.first.symm ▸ hx
    · rw [he,P.last]; exact hy

end
end Kuratowski.Graph

#print axioms Kuratowski.Graph.block_containing_edge
#print axioms Kuratowski.Graph.block_containing_cycle
#print axioms Kuratowski.Graph.blocks_eq_of_two_common
#print axioms Kuratowski.Graph.blockGates
#print axioms Kuratowski.Graph.GateSystem.passes_gate
#print axioms Kuratowski.Graph.through_block_edge

