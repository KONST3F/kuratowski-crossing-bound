import Kuratowski.QuadraticTrace
import Kuratowski.ChordSubdivisions

/-! A native tree and omitted anchor give exact free binary coordinates. -/
namespace Kuratowski.LabelContraction
open scoped Classical BigOperators
noncomputable section
universe u c e f
variable {U : Type u} {C : Type c} {E : Type e} {F : Type f}
open BinaryCycles

/-- Only simple native paths are used. This native specification also allows a
one-vertex interior. -/
structure TreeData (G : Graph U E) where
  edges : Finset E
  routes : ∀ a b, a≠b → ∃ P : G.Path a b, P.edges ⊆ edges
  noAlternate : ∀ e∈edges, ∀ P : G.Path (G.ends e).1 (G.ends e).2,
    P.edges ⊆ edges → e∈P.edges

namespace TreeData
variable {G : Graph U E} (T : TreeData G)

def route {u v : U} (h : u≠v) : G.Path u v := Classical.choose (T.routes u v h)

theorem route_edges {u v : U} (h : u≠v) : (T.route h).edges ⊆ T.edges :=
  Classical.choose_spec (T.routes u v h)

def chain (u v : U) : Finset E := if h : u=v then ∅ else (T.route h).edges

theorem chain_sub (u v : U) : T.chain u v ⊆ T.edges := by
  by_cases h : u=v
  · simp [chain,h]
  · simpa [chain,h] using T.route_edges h

theorem chain_different {u v : U} (h : u≠v) : T.chain u v=(T.route h).edges := by
  simp [chain,h]

theorem chain_boundary [Fintype E] [Fintype F] {G' : Graph (Option U) (E ⊕ F)}
    (hG' : ∀ e, G'.ends (.inl e)=(some (G.ends e).1,some (G.ends e).2)) (u v : U) :
    boundary G' (indicator ((T.chain u v).map Function.Embedding.inl)) =
      atom (some u)+atom (some v) := by
  by_cases h : u=v
  · subst v
    rw [show T.chain u u=∅ by simp [chain],Finset.map_empty,boundary_indicator,Finset.sum_empty,
      TripodRank.add_self_char_two]
  · let vert : U ↪ Option U := ⟨some, fun _ _ h => Option.some.inj h⟩
    let P := (T.route h).mapNative vert Function.Embedding.inl hG'
    rw [T.chain_different h,← (T.route h).mapNative_edges vert Function.Embedding.inl hG']
    exact boundary_path P

theorem only_zero_cycle [Fintype U] [Fintype E] (hG : G.Loopless) (z : E → F₂)
    (hz : z∈cycle G) (hT : ∀ e, e∉T.edges → z e=0) : z=0 := by
  funext e
  by_contra he
  have heT : e∈T.edges := by by_contra hn; exact he (hT e hn)
  obtain ⟨P,hP,hzP⟩ := supported_alternate G hG z hz e he
  exact hP (T.noAlternate e heT P (fun f hf => by
    by_contra hn
    exact hzP f hf (hT f hn)))

abbrev Free (anchor : F) := {e : E // e∉T.edges} ⊕ {l : F // l≠anchor}

def inc (anchor : F) : T.Free anchor ↪ E ⊕ F :=
  Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.subtype _)

variable [LinearOrder C] (D : Frame U C E F)
variable (TD : TreeData D.inside) (a : F)

def generator (j : TD.Free a) : Finset (E ⊕ F) :=
  match j with
  | .inl e => insert (.inl e.val)
      ((TD.chain (D.inside.ends e.val).1 (D.inside.ends e.val).2).map Function.Embedding.inl)
  | .inr l => (((TD.chain (D.foot l.val).1 (D.foot a).1).map Function.Embedding.inl) ∪
      {.inr a,.inr l.val})

omit [LinearOrder C] in
theorem generator_mem_free (j i : TD.Free a) : TD.inc a i∈TD.generator D a j ↔ i=j := by
  have nt (x : {e : E // e∉TD.edges}) (u v : U) : x.val∉TD.chain u v :=
    fun h => x.property (TD.chain_sub u v h)
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [inc,generator,nt,Subtype.ext_iff]
    | inr j => simp [inc,generator,nt]
  | inr i =>
    cases j with
    | inl j => simp [inc,generator]
    | inr j => simp [inc,generator,i.property,Subtype.ext_iff]

omit [LinearOrder C] in
theorem generator_mem_anchor (j : TD.Free a) :
    (.inr a : E ⊕ F)∈TD.generator D a j ↔ j.isRight := by
  cases j <;> simp [generator]

omit [LinearOrder C] in
theorem generator_cycle [Fintype E] [Fintype F] (j : TD.Free a) :
    indicator (TD.generator D a j)∈cycle (merged D) := by
  have hx (x y : U) :
      boundary (merged D) (indicator ((TD.chain x y).map Function.Embedding.inl)) =
        atom (some x) + atom (some y) :=
    TD.chain_boundary (fun _ => rfl) x y
  change boundary (merged D) (indicator (TD.generator D a j))=0
  cases j with
  | inl e =>
    have he : (.inl e.val : E ⊕ F)∉
        (TD.chain (D.inside.ends e.val).1 (D.inside.ends e.val).2).map Function.Embedding.inl := by
      simp only [Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
      exact fun h => e.property (TD.chain_sub _ _ h)
    unfold generator
    rw [boundary_indicator, Finset.sum_insert he, ← boundary_indicator, hx]
    exact TripodRank.add_self_char_two _
  | inr l =>
    let S : Finset (E ⊕ F) := (TD.chain (D.foot l.val).1 (D.foot a).1).map Function.Embedding.inl
    have hS : Disjoint S ({(.inr a : E ⊕ F),.inr l.val} : Finset (E ⊕ F)) := by
      rw [Finset.disjoint_left]
      simp [S]
    have hn : (.inr a : E ⊕ F)∉({(.inr l.val : E ⊕ F)} : Finset (E ⊕ F)) := by
      simpa using l.property.symm
    change boundary (merged D) (indicator (S ∪ {.inr a,.inr l.val}))=0
    rw [boundary_indicator,Finset.sum_union hS,← boundary_indicator (merged D) S,hx,
      Finset.sum_insert hn,Finset.sum_singleton]
    change (atom (some (D.foot l.val).1)+atom (some (D.foot a).1)) +
      ((atom (some (D.foot a).1)+atom (none : Option U))+
       (atom (some (D.foot l.val).1)+atom (none : Option U)))=0
    rw [show ∀ x y z : Option U → F₂, (x+y)+((y+z)+(x+z))=(x+x)+(y+y)+(z+z) by
      intros; abel]
    simp only [TripodRank.add_self_char_two]

omit [LinearOrder C] in
theorem generator_indicator_free (j i : TD.Free a) :
    indicator (TD.generator D a j) (TD.inc a i) = if i=j then 1 else 0 := by
  simp [indicator,TD.generator_mem_free]

/-- Every cycle vector is recovered from the included non-tree edges and all
real feet except a fixed anchor. -/
def expand [Fintype E] [Fintype F] : (TD.Free a → F₂) →ₗ[F₂] ((E ⊕ F) → F₂) where
  toFun x := ∑ j : TD.Free a, x j • indicator (TD.generator D a j)
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [LinearOrder C] in
theorem expand_cycle [Fintype E] [Fintype F] (x : TD.Free a → F₂) :
    TD.expand D a x∈cycle (merged D) := by
  exact Submodule.sum_mem _ (fun j _ => (cycle (merged D)).smul_mem _ (TD.generator_cycle D a j))

omit [LinearOrder C] in
theorem expand_free [Fintype E] [Fintype F] (x : TD.Free a → F₂) (i : TD.Free a) :
    TD.expand D a x (TD.inc a i) = x i := by
  change (∑ j : TD.Free a, x j • indicator (TD.generator D a j)) (TD.inc a i) = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,TD.generator_indicator_free]
  simp [mul_ite,eq_comm (a:=i)]

def legs [Fintype E] [Fintype F] : Finset (TD.Free a) :=
  Finset.univ.filter (fun j : TD.Free a => j.isRight = true)

omit [LinearOrder C] in
theorem expand_anchor [Fintype E] [Fintype F] (x : TD.Free a → F₂) :
    TD.expand D a x (.inr a) = ∑ j∈TD.legs D a,x j := by
  change (∑ j : TD.Free a, x j • indicator (TD.generator D a j)) (.inr a) = _
  rw [Finset.sum_apply]
  simp [legs,Finset.sum_filter,Pi.smul_apply,smul_eq_mul,indicator,TD.generator_mem_anchor,mul_ite]

omit [LinearOrder C] in
theorem cycle_zero_free [Fintype U] [Fintype E] [Fintype F] (hG : D.inside.Loopless)
    (z : (E ⊕ F) → F₂) (hz : z∈cycle (merged D)) (hzFree : ∀ i, z (TD.inc a i)=0) :
    z=0 := by
  have hoff (l : F) (hl : l≠a) : z (.inr l)=0 := hzFree (.inr ⟨l,hl⟩)
  have ha : z (.inr a)=0 := by
    have hr := congrFun (show boundary (merged D) z=0 from hz) none
    rw [merged_boundary_root D z,Finset.sum_eq_single a] at hr
    · exact hr
    · intro l _ hl
      exact hoff l hl
    · simp
  have hf : footCoordinates z = 0 := by
    funext l
    change z (.inr l)=0
    by_cases h : l=a
    · simpa [h] using ha
    · exact hoff l h
  obtain ⟨y,hy,hyz⟩ := merged_cycle_zeroFeet D z hz hf
  have h0 := TD.only_zero_cycle hG y hy (fun e he =>
    (congrFun hyz (.inl e)).trans (hzFree (.inl ⟨e,he⟩)))
  rw [← hyz,h0,map_zero]

omit [LinearOrder C] in
theorem expand_range [Fintype U] [Fintype E] [Fintype F] (hG : D.inside.Loopless) :
    LinearMap.range (TD.expand D a)=cycle (merged D) := by
  ext z
  refine ⟨?_,?_⟩
  · rintro ⟨x,rfl⟩
    exact TD.expand_cycle D a x
  · intro hz
    let x := z ∘ TD.inc a
    have h := TD.cycle_zero_free D a hG (z - TD.expand D a x)
      ((cycle (merged D)).sub_mem hz (TD.expand_cycle D a x)) (by
        intro i
        change z (TD.inc a i) - TD.expand D a x (TD.inc a i)=0
        rw [TD.expand_free D a]
        exact sub_self _)
    exact ⟨x,(sub_eq_zero.mp h).symm⟩

def returnLeg : Set (TD.Free a) := {i | match i with
  | .inl _ => False
  | .inr l => (D.foot l.val).2 = (D.foot a).2}

def allowed (i j : TD.Free a) : Prop := ¬ sameLabelOff D (TD.inc a i) (TD.inc a j)

omit [LinearOrder C] in
theorem returnLeg_in_legs [Fintype E] [Fintype F] :
    ∀ i∈TD.returnLeg D a, i∈TD.legs D a := by
  intro i hi
  cases i with
  | inl i => exact False.elim hi
  | inr i => simp [legs]

omit [LinearOrder C] in
theorem allowed_symm (i j : TD.Free a) : TD.allowed D a i j ↔ TD.allowed D a j i := by
  have hh (x y : E ⊕ F) : sameLabelOff D x y → sameLabelOff D y x := by
    rintro ⟨l,m,hl,hm,hn,he⟩
    exact ⟨m,l,hm,hl,hn.symm,he.symm⟩
  exact ⟨fun h hc => h (hh _ _ hc),fun h hc => h (hh _ _ hc)⟩

omit [LinearOrder C] in
theorem bad_cases (x y : E ⊕ F) (h : sameLabelOff D x y) :
    (∃ i j, x = TD.inc a i ∧ y = TD.inc a j ∧ i ≠ j ∧ ¬ TD.allowed D a i j) ∨
    (∃ j ∈ TD.returnLeg D a, x = .inr a ∧ y = TD.inc a j) ∨
    (∃ j ∈ TD.returnLeg D a, y = .inr a ∧ x = TD.inc a j) := by
  obtain ⟨i,j,rfl,rfl,hij,he⟩ := h
  by_cases hi : i=a
  · subst i
    exact Or.inr (Or.inl ⟨.inr ⟨j,hij.symm⟩,he.symm,rfl,rfl⟩)
  · by_cases hj : j=a
    · subst j
      exact Or.inr (Or.inr ⟨.inr ⟨i,hi⟩,he,rfl,rfl⟩)
    · refine Or.inl ⟨.inr ⟨i,hi⟩,.inr ⟨j,hj⟩,rfl,rfl,?_,?_⟩
      · intro hh
        exact hij (congrArg Subtype.val (Sum.inr.inj hh))
      · exact fun H => H ⟨i,j,rfl,rfl,hij,he⟩

/-- The native path family uses one entry for each actual edge set, not one
for each encoding, orientation or proof of the same path. -/
abbrev CleanSets := {S : Finset (E ⊕ F) // indicator S∈CleanTrace D}

theorem gram_cleanSets :
    C3Gram D = Submodule.span F₂ (Set.range
      (fun p : CleanSets D => PortCoordinates.square (indicator p.val))) := by
  unfold C3Gram
  apply congrArg (Submodule.span F₂)
  ext A
  constructor
  · rintro ⟨z,⟨c,d,Q,S,hQ,he,hr⟩,rfl⟩
    subst z
    exact ⟨⟨S,⟨c,d,Q,S,hQ,he,rfl⟩⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨indicator p.val,p.property,rfl⟩

/-- Exact full-C3 to the free matrices used by matching; every row is the
original indicator of an actual clean path. -/
theorem free_C3 [Fintype U] [Fintype E] [Fintype F] (hG : D.inside.Loopless)
    [LinearOrder (TD.Free a)] (hC3 : C3Gram D=C3Target D)
    (A : TD.Free a → TD.Free a → F₂)
    (hA : PortCoordinates.admissible (TD.legs D a) (TD.returnLeg D a) (TD.allowed D a) A) :
    A∈Submodule.span F₂ (Set.range (fun p : CleanSets D =>
      PortCoordinates.square (PortCoordinates.freeIndicator (TD.inc a) p.val))) := by
  exact PortCoordinates.free_C3_of_full (TD.inc a) (TD.expand D a) (TD.expand_free D a)
    (.inr a) (TD.legs D a) (TD.expand_anchor D a) (sameLabelOff D) (TD.bad_cases D a)
    (fun p : CleanSets D => indicator p.val) (by
      intro A hs hcol hbad
      change A∈Submodule.span F₂ (Set.range
        (fun p : CleanSets D => PortCoordinates.square (indicator p.val)))
      rw [← gram_cleanSets D,hC3]
      refine ⟨hs,?_,hbad⟩
      intro y
      rw [← TD.expand_range D a hG]
      exact hcol y) A hA

/-- A nonreturn leg has the real distinguished unit path: tree travel from
this foot to the omitted anchor, with precisely its two physical outer legs. -/
theorem generator_clean_of_outgoing (l : {f : F // f≠a})
    (hl : (D.foot l.val).2≠(D.foot a).2) :
    indicator (TD.generator D a (.inr l))∈CleanTrace D := by
  let c := (D.foot l.val).2
  let d := (D.foot a).2
  let u := (D.foot l.val).1
  let v := (D.foot a).1
  let kₗ : FullEdge (C:=C) (E:=E) (F:=F) := .inr (.inl l.val)
  let kₐ : FullEdge (C:=C) (E:=E) (F:=F) := .inr (.inl a)
  let S := TD.generator D a (.inr l)
  have sup : S.map (expandMerged (C:=C)) =
      (TD.chain u v).map Function.Embedding.inl ∪ {kₐ,kₗ} := by
    change (((TD.chain u v).map Function.Embedding.inl) ∪
      {(.inr a : E ⊕ F),.inr l.val}).map (expandMerged (C:=C))=_
    rw [Finset.map_union, Finset.map_map, Finset.map_insert, Finset.map_singleton]
    rfl
  by_cases h : u=v
  · have hc : (.inr c : U ⊕ C)≠.inr d := fun hn => hl (Sum.inr.inj hn)
    have hₗ : (full D).Joins kₗ (.inr c) (.inl u) := Or.inr rfl
    have hₐ : (full D).Joins kₐ (.inl u) (.inr d) := by
      exact Or.inl (Prod.ext (congrArg Sum.inl h.symm) rfl)
    obtain ⟨Q,hQ,hQi⟩ := Graph.Path.two_edge_cable hc (by simp) (by simp) kₗ kₐ hₗ hₐ
    refine ⟨c,d,Q,S,fun x hx => ⟨u,(hQi x).mp hx⟩,?_ ,rfl⟩
    rw [sup,hQ]
    rw [show TD.chain u v=∅ by simp [TreeData.chain,h],Finset.map_empty,Finset.empty_union]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_comm
  · obtain ⟨Q,hQi,hQ⟩ := externalize_inside_path D l.val a hl (TD.route h)
    refine ⟨c,d,Q,S,hQi,?_,rfl⟩
    rw [sup,hQ,TD.chain_different h]
    ext x
    simp [kₐ,kₗ,or_left_comm]

theorem outgoing_unit (l : {f : F // f≠a})
    (hl : (D.foot l.val).2≠(D.foot a).2) :
    ∃ p : CleanSets D, ∀ i, TD.inc a i∈p.val ↔ i=.inr l :=
  ⟨⟨TD.generator D a (.inr l),TD.generator_clean_of_outgoing D a l hl⟩,
    fun i => TD.generator_mem_free D a (.inr l) i⟩

end TreeData
end
end Kuratowski.LabelContraction

#print axioms Kuratowski.LabelContraction.TreeData.expand_range
#print axioms Kuratowski.LabelContraction.TreeData.free_C3
#print axioms Kuratowski.LabelContraction.TreeData.outgoing_unit

