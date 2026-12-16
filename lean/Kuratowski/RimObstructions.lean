import Kuratowski.RimWheel
import Mathlib.Tactic.FinCases

namespace Kuratowski.SimpleRim

private def allSpokes : Bool × Fin 3 → Bool := fun _ => true

private def k5Vertex (v : Fin 5) : Fin 3 ⊕ Bool :=
  if v=0 then .inr false else if v=1 then .inr true else .inl (Fin.ofNat 3 (v.val-2))

private def k5Edge (e : Kind.K5.Edge) : WheelEdge allSpokes :=
  let (i,j) := e.val
  if i=0 then
    if j=1 then .inr (.inr ()) else .inr (.inl ⟨(false,Fin.ofNat 3 (j.val-2)),rfl⟩)
  else if i=1 then .inr (.inl ⟨(true,Fin.ofNat 3 (j.val-2)),rfl⟩)
  else if j=4 && i=2 then .inl 2
  else .inl (Fin.ofNat 3 (i.val-2))

private def k5Vertices : Kind.K5.Vertex ↪ (Fin 3 ⊕ Bool) :=
  ⟨k5Vertex,by change ∀ a b, k5Vertex a=k5Vertex b → a=b; decide +kernel⟩

private theorem k5JoinsRaw (e : Kind.K5.Edge) :
    (wheel allSpokes).Joins (k5Edge e) (k5Vertices (Kind.K5.graph.ends e).1)
      (k5Vertices (Kind.K5.graph.ends e).2) := by
  unfold Graph.Joins
  revert e
  decide +kernel

private def k5Edges : Kind.K5.Edge ↪ WheelEdge allSpokes :=
  ⟨k5Edge,by
    intro a b h
    have ha := k5JoinsRaw a
    have hb : (wheel allSpokes).Joins (k5Edge a) (k5Vertices b.val.1) (k5Vertices b.val.2) :=
      h.symm ▸ k5JoinsRaw b
    change (wheel allSpokes).Joins (k5Edge a) (k5Vertices a.val.1) (k5Vertices a.val.2) at ha
    have hstraight (h₁ : k5Vertices a.val.1 = k5Vertices b.val.1)
        (h₂ : k5Vertices a.val.2 = k5Vertices b.val.2) : a=b :=
      Subtype.ext (Prod.ext (k5Vertices.injective h₁) (k5Vertices.injective h₂))
    have hreverse (h₁ : k5Vertices a.val.1 = k5Vertices b.val.2)
        (h₂ : k5Vertices a.val.2 = k5Vertices b.val.1) : a=b := by
      have hre : a.val.2 < a.val.1 := by
        rw [k5Vertices.injective h₂,k5Vertices.injective h₁]
        exact b.property
      exact False.elim (lt_irrefl _ (a.property.trans hre))
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hstraight (congrArg Prod.fst (ha.symm.trans hb)) (congrArg Prod.snd (ha.symm.trans hb))
    · exact hreverse (congrArg Prod.fst (ha.symm.trans hb)) (congrArg Prod.snd (ha.symm.trans hb))
    · exact hreverse (congrArg Prod.snd (ha.symm.trans hb)) (congrArg Prod.fst (ha.symm.trans hb))
    · exact hstraight (congrArg Prod.snd (ha.symm.trans hb)) (congrArg Prod.fst (ha.symm.trans hb))⟩

private def alternatingNeed (q : Bool × Fin 4) : Bool :=
  if q.2=0 ∨ q.2=2 then q.1 else !q.1

private def k33Vertex : (Fin 3 ⊕ Fin 3) → Fin 4 ⊕ Bool
  | .inl x => if x=0 then .inr true else if x=1 then .inl 1 else .inl 3
  | .inr x => if x=0 then .inr false else if x=1 then .inl 0 else .inl 2

private def k33Edge (e : Fin 3 × Fin 3) : WheelEdge alternatingNeed :=
  if e.1=0 then
    if e.2=0 then .inr (.inr ())
    else if e.2=1 then .inr (.inl ⟨(true,0),rfl⟩)
    else .inr (.inl ⟨(true,2),rfl⟩)
  else if e.1=1 then
    if e.2=0 then .inr (.inl ⟨(false,1),rfl⟩)
    else if e.2=1 then .inl 0 else .inl 1
  else
    if e.2=0 then .inr (.inl ⟨(false,3),rfl⟩)
    else if e.2=1 then .inl 3 else .inl 2

private def k33Vertices : Kind.K33.Vertex ↪ (Fin 4 ⊕ Bool) :=
  ⟨k33Vertex,by change ∀ a b, k33Vertex a=k33Vertex b → a=b; decide +kernel⟩

private def k33Edges : Kind.K33.Edge ↪ WheelEdge alternatingNeed :=
  ⟨k33Edge,by change ∀ a b, k33Edge a=k33Edge b → a=b; decide +kernel⟩

private theorem k33Joins (e : Kind.K33.Edge) :
    (wheel alternatingNeed).Joins (k33Edges e) (k33Vertices (Kind.K33.graph.ends e).1)
      (k33Vertices (Kind.K33.graph.ends e).2) := by
  unfold Graph.Joins
  revert e
  decide +kernel

open scoped Classical
noncomputable section
universe u e
variable {V : Type u} {E : Type e} {G : Graph V E} {n : ℕ} [NeZero n]
variable (R : Rim G n) (pole : Bool ↪ V)
variable (hoff : ∀ s j, pole s ≠ R.vertex j)
variable (link : E) (hlink : G.Joins link (pole false) (pole true))
variable (owner : V → CircularOwnership.Owner)
variable (ports : List V) (included : ports.Sublist R.ports)
variable (spokes : ∀ x∈ports, ∀ b, CircularOwnership.Admits owner x b →
  ∃ e, G.Joins e (pole b) x)
open CircularOwnership

private theorem ordered_member {X L : List V} (h : InCircularOrder X L) {x : V} (hx : x∈L) :
    x∈X := by
  obtain ⟨W,hrot,hsub⟩ := h
  exact hrot.mem_iff.mpr (hsub.subset hx)

/-- A cyclic sublist of selected ports is a cyclic sublist of the full
rim. Selection may omit all vertices with no pole edge. -/
theorem ordered_mono_of_sublist {X Y L : List V} (h : X.Sublist Y) (hh : InCircularOrder X L) :
    InCircularOrder Y L := by
  obtain ⟨H,hrot,hsub⟩ := hh
  have HC : Relation.Comp List.IsRotated List.Sublist H Y := ⟨X,hrot.symm,h⟩
  rw [List.comp_isRotated_sublist] at HC
  obtain ⟨M,hm,hy⟩ := HC
  exact ⟨M,hy.symm,hsub.trans hm⟩

private def tri (a b c : V) (i : Fin 3) : V := ([a,b,c]).getD i.val a
private def quad (a b c d : V) (i : Fin 4) : V := ([a,b,c,d]).getD i.val a

private theorem reorient_inj (s : Bool) : Function.Injective (fun b : Bool => if b then s else !s) := by
  cases s <;> intro a b h <;> cases a <;> cases b <;> simp_all

include hoff hlink included spokes

/-- Three distinct shared ports produce an actual K5 subdivision, including
the original pole edge and both actual spokes at each port. -/
theorem three_shared_obstruction (hn : 1<n) (h : ThreeShared owner ports) :
    Nonempty (Subdivision Kind.K5.graph G) := by
  obtain ⟨a,b,c,hO,ha,hb,hc⟩ := h
  have hh : InCircularOrder ports (List.ofFn (tri a b c)) := by
    change InCircularOrder ports [a,b,c]
    exact hO
  obtain ⟨m,p,hp,hpick⟩ := R.ordered_pick _ (ordered_mono_of_sublist included hh)
  let Q := R.rotate m
  have hQ (s : Bool) (i : Fin n) : pole s≠Q.vertex i := hoff s (m+i)
  have hsp (q : {x // allSpokes x=true}) :
      ∃ e, G.Joins e (pole q.val.1) (Q.vertex (p q.val.2)) := by
    obtain ⟨⟨s,i⟩,_⟩ := q
    change ∃ e, G.Joins e (pole s) (Q.vertex (p i))
    rw [hpick]
    apply spokes _ (ordered_member hO ?_) _ (Or.inl ?_)
    · fin_cases i <;> simp [tri]
    · fin_cases i <;> simp [tri,ha,hb,hc]
  let S := wheelSubdivision Q p hp pole hQ allSpokes link hlink hsp hn (by decide)
  exact ⟨S.takeSubgraph k5Vertices k5Edges k5JoinsRaw⟩

/-- Four cyclically alternating actual ports, plus the actual pole edge,
produce an actual K3,3 subdivision. -/
theorem alternating_obstruction (hn : 1<n) (h : Alternates owner ports) :
    Nonempty (Subdivision Kind.K33.graph G) := by
  obtain ⟨s,a,b,c,d,hO,ha,hb,hc,hd⟩ := h
  have hh : InCircularOrder ports (List.ofFn (quad a b c d)) := by
    change InCircularOrder ports [a,b,c,d]
    exact hO
  obtain ⟨m,p,hp,hpick⟩ := R.ordered_pick _ (ordered_mono_of_sublist included hh)
  let Q := R.rotate m
  let poles : Bool ↪ V := (⟨fun b => if b then s else !s,reorient_inj s⟩ : Bool ↪ Bool).trans pole
  have hQ (b : Bool) (i : Fin n) : poles b≠Q.vertex i := hoff _ (m+i)
  have hl : G.Joins link (poles false) (poles true) := by
    cases s
    · exact hlink.symm
    · exact hlink
  have hsp (q : {x // alternatingNeed x=true}) :
      ∃ e, G.Joins e (poles q.val.1) (Q.vertex (p q.val.2)) := by
    obtain ⟨⟨side,i⟩,hq⟩ := q
    change ∃ e, G.Joins e (poles side) (Q.vertex (p i))
    rw [hpick]
    have hm : quad a b c d i∈[a,b,c,d] := by fin_cases i <;> simp [quad]
    change ∃ e, G.Joins e (pole (if side then s else !s)) _
    apply spokes _ (ordered_member hO hm)
    change alternatingNeed (side,i)=true at hq
    fin_cases i <;> cases side <;> simp [alternatingNeed,quad] at hq ⊢
    all_goals assumption
  let S := wheelSubdivision Q p hp poles hQ alternatingNeed link hl hsp hn (by decide)
  exact ⟨S.takeSubgraph k33Vertices k33Edges k33Joins⟩

/-- Actual fully labelled native alternatives once the covering face's
simple rim and all direct original spokes are supplied. -/
theorem split_or_kuratowski (hn : 1<n) :
    SplitOrder owner ports ∨ ∃ S : Finset E, IsKuratowski G S := by
  rcases split_dichotomy owner ports with hs|hs|hs
  · exact Or.inl hs
  · obtain ⟨S⟩ := three_shared_obstruction R pole hoff link hlink owner ports included spokes hn hs
    exact Or.inr ⟨S.edges,Kind.K5,S,rfl⟩
  · obtain ⟨S⟩ := alternating_obstruction R pole hoff link hlink owner ports included spokes hn hs
    exact Or.inr ⟨S.edges,Kind.K33,S,rfl⟩

/-- Extract exactly the native pole contacts from a covering face rim. -/
def nativeContacts : List V := R.ports.filter (fun x => decide (∃ b e, G.Joins e (pole b) x))

def nativeOwner (x : V) : Owner :=
  if ∃ e, G.Joins e (pole true) x then
    if ∃ e, G.Joins e (pole false) x then .shared else .one true
  else .one false

omit hoff hlink included spokes in
theorem mem_nativeContacts (x : V) :
    x∈nativeContacts R pole ↔ x∈R.ports ∧ ∃ b e, G.Joins e (pole b) x := by
  simp [nativeContacts]

omit hoff hlink included spokes in
theorem nativeOwner_admits {x : V} (hx : x∈nativeContacts R pole) (b : Bool) :
    Admits (nativeOwner (G:=G) pole) x b ↔ ∃ e, G.Joins e (pole b) x := by
  have h := (mem_nativeContacts R pole x).mp hx
  by_cases ht : ∃ e, G.Joins e (pole true) x <;> by_cases hf : ∃ e, G.Joins e (pole false) x <;>
    cases b <;> simp [nativeOwner,Admits,ht,hf]
  exfalso
  obtain ⟨side,e,he⟩ := h.2
  cases side
  · exact hf ⟨e,he⟩
  · exact ht ⟨e,he⟩

omit included spokes in
theorem native_contacts_split_or_kuratowski (hn : 1<n) :
    SplitOrder (nativeOwner (G:=G) pole) (nativeContacts R pole) ∨ ∃ S : Finset E, IsKuratowski G S :=
  split_or_kuratowski R pole hoff link hlink (nativeOwner (G:=G) pole) (nativeContacts R pole)
    List.filter_sublist (fun _ hx b h => (nativeOwner_admits R pole hx b).mp h) hn

end
#print axioms native_contacts_split_or_kuratowski
#print axioms three_shared_obstruction
#print axioms alternating_obstruction
#print axioms split_or_kuratowski

end Kuratowski.SimpleRim

