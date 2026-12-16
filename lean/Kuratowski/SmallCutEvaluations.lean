import Kuratowski.BGMixedDeletions
import Kuratowski.QuadraticTrace

/-! Small edge cuts, keeping original edge identities throughout. -/
namespace Kuratowski.UnitRouting.Stage
open Split
open scoped Classical
universe u v
noncomputable section
variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (G : Graph V E)

def triLeft : Fin 3 → Fin 3 := Fin.cases 0 (Fin.cases 0 fun _ => 1)
def triRight : Fin 3 → Fin 3 := Fin.cases 1 (Fin.cases 2 fun _ => 2)

def IsTriangleSubset (T : Finset E) (x : Fin 3 → V) : Prop :=
  ∀ e∈T, ∃ k, G.Joins e (x (triLeft k)) (x (triRight k))

def Cut (R : V → Prop) (a b : V) : Prop := (R a ∧ ¬R b) ∨ (¬R a ∧ R b)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem cut_joins {R : V → Prop} {e : E} {a b : V}
    (h : G.Joins e a b) :
    Cut R (G.ends e).1 (G.ends e).2 ↔ Cut R a b := by
  rcases h with h | h
  · rw [h]
  · rw [h]
    simp [Cut,or_comm,and_comm]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem triangle_cut_card (hG : G.IsSimple) (R : V → Prop) (T Y : Finset E)
    (x : Fin 3 → V) (ht : IsTriangleSubset G T x)
    (hY : ∀ e∈Y, e∈T ∧ Cut R (G.ends e).1 (G.ends e).2) : Y.card ≤ 2 := by
  let I : Finset (Fin 3) := Finset.univ.filter fun k => Cut R (x (triLeft k)) (x (triRight k))
  have same {k : Fin 3} (h : R (x (triLeft k)) ↔ R (x (triRight k))) : k∉I := by
    intro hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨a,b⟩|⟨a,b⟩
    · exact b (h.mp a)
    · exact a (h.mpr b)
  have jk0 (h : R (x 0) ↔ R (x 1)) : (0 : Fin 3)∉I := same h
  have jk1 (h : R (x 0) ↔ R (x 2)) : (1 : Fin 3)∉I := same h
  have jk2 (h : R (x 1) ↔ R (x 2)) : (2 : Fin 3)∉I := same h
  have hk : ∃ k : Fin 3, k∉I := by
    by_cases h0 : R (x 0)
    · by_cases h1 : R (x 1)
      · exact ⟨0,jk0 (iff_of_true h0 h1)⟩
      · by_cases h2 : R (x 2)
        · exact ⟨1,jk1 (iff_of_true h0 h2)⟩
        · exact ⟨2,jk2 (iff_of_false h1 h2)⟩
    · by_cases h1 : R (x 1)
      · by_cases h2 : R (x 2)
        · exact ⟨2,jk2 (iff_of_true h1 h2)⟩
        · exact ⟨1,jk1 (iff_of_false h0 h2)⟩
      · exact ⟨0,jk0 (iff_of_false h0 h1)⟩
  have hI : I.card ≤ 2 := by
    obtain ⟨k,hk⟩ := hk
    have hh : I ⊂ (Finset.univ : Finset (Fin 3)) := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun eq => hk (eq.symm ▸ Finset.mem_univ _)⟩
    have h := Finset.card_lt_card hh
    simp at h
    omega
  have existsId (e : Y) : ∃ k : Fin 3, G.Joins e.1 (x (triLeft k)) (x (triRight k)) :=
    ht e.1 (hY e.1 e.2).1
  let a (e : Y) : Fin 3 := Classical.choose (existsId e)
  have he (e : Y) : G.Joins e.1 (x (triLeft (a e))) (x (triRight (a e))) :=
    Classical.choose_spec (existsId e)
  have ha (e : Y) : a e∈I := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(cut_joins G (he e)).mp (hY e.1 e.2).2⟩
  have hi : Function.Injective (fun e : Y => (⟨a e,ha e⟩ : I)) := by
    intro e f hef
    have hab := congrArg Subtype.val hef
    have hf := he f
    have hex := he e
    change a e = a f at hab
    rw [hab] at hex
    exact Subtype.ext (hG.2 (by
      rcases hf with hf | hf
      · rw [hf]
        exact hex
      · rw [hf]
        exact hex.symm))
  have hc := Fintype.card_le_of_injective (fun e : Y => (⟨a e,ha e⟩ : I)) hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans hI

def ReachAvoiding (T : Finset E) (a b : V) : Prop :=
  b=a ∨ ∃ P : G.Path a b, Disjoint P.edges T

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem reach_vertex {T : Finset E} {a b : V} (P : G.Path a b)
    (hP : Disjoint P.edges T) (i : Fin (P.length+1)) :
    ReachAvoiding G T a (P.vertex i) := by
  by_cases hi : i=0
  · exact Or.inl (hi ▸ P.first)
  let Q := (P.segment 0 i (Fin.pos_iff_ne_zero.mpr hi)).adjust P.first rfl
  refine Or.inr ⟨Q,Finset.disjoint_left.mpr ?_⟩
  intro e he hf
  apply Finset.disjoint_left.mp hP _ hf
  rw [Graph.Path.adjust_edges] at he
  obtain ⟨j,hj⟩ := ((P.segment 0 i (Fin.pos_iff_ne_zero.mpr hi)).mem_edges _).mp he
  exact (P.mem_edges _).mpr ⟨Graph.Ramp.segE P 0 i j,hj⟩

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem reach_grow {T : Finset E} {a b c : V} {e : E}
    (h : ReachAvoiding G T a b) (he : G.Joins e b c) (heT : e∉T) :
    ReachAvoiding G T a c := by
  by_cases hc : ReachAvoiding G T a c
  · exact hc
  by_cases hcb : c=b
  · exact hcb.symm ▸ h
  rcases h with h | ⟨P,hP⟩
  · subst b
    have hn : a≠c := fun h => hcb h.symm
    let rank (v : V) : ℕ := if v=c then 1 else 0
    let A : Graph.Ramp G rank a c :=
      .cons e he (by simp [rank,hn]) (.nil _)
    let Q := A.toPath hn
    have hQ : Q.edges={e} := by
      rw [Graph.Ramp.path_edges]
      simp [A,Graph.Ramp.support,Graph.Ramp.edgesList]
    refine Or.inr ⟨Q,?_⟩
    rw [hQ]
    exact Finset.disjoint_left.mpr (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ heT)
  let S := P.reverse
  have hv (i : Fin (S.length+1)) : S.vertex i≠c :=
    fun hi => hc (hi ▸ reach_vertex G P hP i.rev)
  let Q := prepend G S he.symm hv
  refine Or.inr ⟨Q.reverse,?_⟩
  rw [Graph.Path.reverse_edges]
  apply Finset.disjoint_left.mpr
  intro f hf hfT
  obtain ⟨j,hj⟩ := (Q.mem_edges f).mp hf
  rcases prepend_edge_cases G S he.symm hv j with hk | ⟨i,hi⟩
  · exact heT (hk.symm ▸ hj ▸ hfT)
  · have hh : f∈S.edges := (S.mem_edges _).mpr ⟨i,hi.symm.trans hj⟩
    rw [Graph.Path.reverse_edges] at hh
    exact Finset.disjoint_left.mp hP hh hfT

omit [DecidableEq V] [Fintype V] [Fintype E] in
private theorem triangle_crossing_deleted (T : Finset E) (a : V) {e : E}
    (h : Cut (ReachAvoiding G T a) (G.ends e).1 (G.ends e).2) : e∈T := by
  by_contra ht
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact hb (reach_grow G ha (Or.inl rfl) ht)
  · exact ha (reach_grow G hb (Or.inr rfl) ht)

theorem triangle_deleted_paths (hG : G.IsSimple) (hsize : 4≤Fintype.card V)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b)
    (T : Finset E) (x : Fin 3 → V) (ht : IsTriangleSubset G T x) (a b : V) (hab : a≠b) :
    ∃ P : G.Path a b, Disjoint P.edges T := by
  by_contra hcontra
  let R := ReachAvoiding G T a
  let Y : Finset E := Finset.univ.filter fun e => Cut R (G.ends e).1 (G.ends e).2
  have ha : R a := Or.inl rfl
  have hb : ¬R b := fun h => h.elim (fun h => hab h.symm) hcontra
  have hl (e : E) (he : e∈Y) : e∈T ∧ Cut R (G.ends e).1 (G.ends e).2 :=
    let hcut := (Finset.mem_filter.mp he).2
    ⟨triangle_crossing_deleted G T a hcut,hcut⟩
  have hy : Y.card≤2 := triangle_cut_card G hG R T Y x ht hl
  obtain ⟨P,_,hPY⟩ := mixed_deletion_path G hG.1 hsize hc ∅ Y (by simpa using hy)
    a b (Finset.notMem_empty _) (Finset.notMem_empty _) hab
  have hp (i : Fin P.length) : R (P.vertex i.castSucc) = R (P.vertex i.succ) := by
    apply propext
    have hh : ¬Cut R (P.vertex i.castSucc) (P.vertex i.succ) := by
      intro hh
      have hj := (cut_joins G (P.adjacent i)).mpr hh
      exact Finset.disjoint_left.mp hPY ((P.mem_edges _).mpr ⟨i,rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact ⟨fun h => by by_contra h'; exact hh (Or.inl ⟨h,h'⟩),
      fun h => by by_contra h'; exact hh (Or.inr ⟨h',h⟩)⟩
  have hg (i : Fin (P.length+1)) : R (P.vertex i) := by
    refine Fin.induction (by simpa only [P.first] using ha) (fun j ih => ?_) i
    exact hp j ▸ ih
  exact hb (P.last ▸ hg (Fin.last P.length))

#print axioms triangle_deleted_paths
end
end Kuratowski.UnitRouting.Stage

namespace Kuratowski.LabelContraction
open UnitRouting.Stage
open BinaryCycles
open scoped Classical BigOperators
universe u v e w
noncomputable section
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable [LinearOrder C] (D : Frame U C E F)
variable [DecidableEq U] [Fintype U] [Fintype C] [Fintype E] [Fintype F]

abbrev FullId := FullEdge (C:=C) (E:=E) (F:=F)

def fullCollapse (z : FullId (C:=C) (E:=E) (F:=F) → F₂) : (E ⊕ F) → F₂ :=
  fun i => z (expandMerged i)

theorem collapse_boundary
    (z : FullId (C:=C) (E:=E) (F:=F) → F₂) :
    boundary (merged D) (fullCollapse z) =
      potential (fun x => atom (contract x)) (boundary (full D) z) := by
  let L : (U ⊕ C) → Option U → F₂ := fun x => atom (contract x)
  change (∑ e : E ⊕ F, z (expandMerged e) • edgeDir (merged D) e) =
    potential L (∑ e : FullId (C:=C) (E:=E) (F:=F), z e • edgeDir (full D) e)
  rw [map_sum]
  have h (e : FullId (C:=C) (E:=E) (F:=F)) :
      potential L (z e • edgeDir (full D) e) = z e • mappedDir D e := by
    rw [map_smul]
    simp only [edgeDir,map_add,potential_atom,mappedDir,L]
  simp only [h,←mappedDir_of_merged D]
  rw [Fintype.sum_sum_type (f:=fun e : E ⊕ F => z (expandMerged e) • mappedDir D (expandMerged e))]
  rw [Fintype.sum_sum_type (f:=fun e : FullId (C:=C) (E:=E) (F:=F) => z e • mappedDir D e)]
  rw [Fintype.sum_sum_type (f:=fun e : F ⊕ {p : C×C // p.1 < p.2} => z (.inr e) • mappedDir D (.inr e))]
  have hz (x : {p : C×C // p.1 < p.2}) :
      mappedDir D (.inr (.inr x)) = 0 := TripodRank.add_self_char_two _
  simp only [hz,smul_zero,Finset.sum_const_zero,add_zero]
  rfl

theorem collapse_cycle {z : FullId (C:=C) (E:=E) (F:=F) → F₂}
    (h : z ∈ cycle (full D)) : fullCollapse z ∈ cycle (merged D) := by
  change boundary (full D) z = 0 at h
  change boundary (merged D) (fullCollapse z) = 0
  rw [collapse_boundary D,h,map_zero]

omit [Fintype E] [Fintype F] in
private theorem mixed_full_avoid
    (hG : (full D).Loopless) (hsize : 4≤Fintype.card (U⊕C)) (hc : FullConnection D)
    (X : Finset (U⊕C)) (Y : Finset (FullId (C:=C) (E:=E) (F:=F))) (hXY : X.card+Y.card≤2)
    (a b : U⊕C) (ha : a∉X) (hb : b∉X) (hab : a≠b) :
    ∃ P : (full D).Path a b, (∀ i,P.vertex i∉X) ∧ Disjoint P.edges Y :=
  mixed_deletion_path (full D) hG hsize
    (fun X hX a b ha hb => by
      by_cases hh : a=b
      · exact Or.inl ⟨hh,ha⟩
      · exact Or.inr (hc.avoiding X (by omega) a b hh ha hb))
    X Y hXY a b ha hb hab

theorem internal_eval_without_label
    (hG : (full D).Loopless) (hsize : 4≤Fintype.card (U⊕C)) (hc : FullConnection D)
    (c : C) (e : E) :
    ∃ z ∈ cycle (merged D), (∀ l : F,(D.foot l).2=c → z (.inr l)=0) ∧ z (.inl e)=1 := by
  let f : FullId (C:=C) (E:=E) (F:=F) := .inl e
  let a := (full D).ends f |>.1
  let b := (full D).ends f |>.2
  obtain ⟨P,hP,hE⟩ := mixed_full_avoid D hG hsize hc {Sum.inr c} {f}
    (by simp) a b (by simp [a,f,full]) (by simp [b,f,full]) (hG f)
  have he : f∉P.edges := fun hh => Finset.disjoint_left.mp hE hh (Finset.mem_singleton_self _)
  let s := insert f P.edges
  refine ⟨fullCollapse (indicator s),collapse_cycle D (cycle_close P he),?_,?_⟩
  · intro l hl
    have hc' : (full D).Incident (.inr (.inl l)) (.inr c) := by
      exact Or.inr (congrArg Sum.inr hl)
    have hnot : (.inr (.inl l) : FullId (C:=C) (E:=E) (F:=F))∉P.edges := by
      intro hh
      obtain ⟨i,hi⟩ := P.incident_vertex hh hc'
      exact hP i (hi ▸ Finset.mem_singleton_self _)
    change indicator s (.inr (.inl l))=0
    simp [indicator,s,f,hnot]
  · change indicator s f=1
    simp [s,indicator]

def oldTriangle (T : Finset E) : Finset (E ⊕ F) := T.map Function.Embedding.inl

theorem triangle_eval_range
    (hG : (full D).IsSimple) (hsize : 4≤Fintype.card (U⊕C)) (hc : FullConnection D)
    (T : Finset E) (x : Fin 3 → U) (hT : IsTriangleSubset D.inside T x) :
    LinearMap.range (deleteEval (merged D) (oldTriangle (F:=F) T)) = ⊤ := by
  let P₀ : Finset (FullId (C:=C) (E:=E) (F:=F)) := T.map Function.Embedding.inl
  have hp₀ : IsTriangleSubset (full D) P₀ (Sum.inl ∘ x) := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨k,hk⟩ := hT e he
    exact ⟨k,hk.elim
      (fun h => Or.inl (congrArg (Prod.map Sum.inl Sum.inl) h))
      (fun h => Or.inr (congrArg (Prod.map Sum.inl Sum.inl) h))⟩
  let J := oldTriangle (F:=F) T
  have hconn : ∀ X : Finset (U⊕C), X.card<3 → ∀ a b, a∉X → b∉X → 
      UnitRouting.Split.ConnectsWithout (full D) X a b := by
    intro X hX a b ha hb
    by_cases hab : a=b
    · exact Or.inl ⟨hab,ha⟩
    · exact Or.inr (hc.avoiding X (by omega) a b hab ha hb)
  change LinearMap.range (deleteEval (merged D) J) = ⊤
  apply top_unique
  rw [← (Pi.basisFun F₂ J).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hgj : expandMerged (C:=C) j.1 ∈ P₀ := by
    obtain ⟨e,he,hes⟩ := Finset.mem_map.mp j.2
    exact Finset.mem_map.mpr ⟨e,he,congrArg (expandMerged (C:=C)) hes⟩
  let f : FullId (C:=C) (E:=E) (F:=F) := expandMerged j.1
  obtain ⟨P,hP⟩ := triangle_deleted_paths (full D) hG hsize hconn P₀ _ hp₀ _ _ (hG.1 f)
  have he : f∉P.edges := fun h => Finset.disjoint_left.mp hP h hgj
  let z := fullCollapse (indicator (insert f P.edges))
  refine ⟨⟨z,collapse_cycle D (cycle_close P he)⟩,?_⟩
  ext j'
  have hj' : expandMerged (C:=C) j'.1 ∈ P₀ := by
    obtain ⟨e,he,hes⟩ := Finset.mem_map.mp j'.2
    exact Finset.mem_map.mpr ⟨e,he,congrArg (expandMerged (C:=C)) hes⟩
  have hn : expandMerged (C:=C) j'.1∉P.edges := fun h => Finset.disjoint_left.mp hP h hj'
  change indicator (insert f P.edges) (expandMerged j'.1) = (Pi.basisFun F₂ J j) j'
  by_cases hh : j'=j
  · subst j'
    simp [indicator,Pi.basisFun_apply,f]
  · have hh' : expandMerged (C:=C) j'.1 ≠ f :=
      fun h => hh (Subtype.ext ((expandMerged (C:=C)).injective h))
    simp [indicator,Pi.basisFun_apply,hh,hh',hn]

/-- Optional slots of the old triangle can be prescribed simultaneously. The
inactive coordinates are immaterial; an actual edge has one slot. -/
theorem triangle_eval_option_keys
    (hG : (full D).IsSimple) (hsize : 4≤Fintype.card (U⊕C)) (hc : FullConnection D)
    (keys : Fin 3 → Option E) (x : Fin 3 → U)
    (hEnds : ∀ k e, keys k=some e → D.inside.Joins e (x (triLeft k)) (x (triRight k)))
    (hOnce : ∀ i j e, keys i=some e → keys j=some e → i=j)
    (c : Fin 3 → F₂) :
    ∃ z ∈ cycle (merged D), ∀ k e, keys k=some e → z (.inl e)=c k := by
  let T : Finset E := Finset.univ.filter fun e => ∃ k, keys k=some e
  have hMem (e : E) : e∈T ↔ ∃ k, keys k=some e := by simp [T]
  have hT : IsTriangleSubset D.inside T x := by
    intro e he
    obtain ⟨k,hk⟩ := (hMem _).mp he
    exact ⟨k,hEnds _ _ hk⟩
  let J := oldTriangle (F:=F) T
  have chooseK (j : J) : ∃ k e, keys k=some e ∧ (Sum.inl e : E⊕F)=j.1 := by
    obtain ⟨e,he,hj⟩ := Finset.mem_map.mp j.2
    obtain ⟨k,hk⟩ := (hMem _).mp he
    exact ⟨k,e,hk,hj⟩
  let val (j : J) := c (Classical.choose (chooseK j))
  have hr : val ∈ LinearMap.range (deleteEval (merged D) J) := by
    rw [triangle_eval_range D hG hsize hc T x hT]
    exact Submodule.mem_top
  obtain ⟨z,hz⟩ := hr
  refine ⟨z,z.2,?_⟩
  intro k e he
  let j : J := ⟨.inl e,Finset.mem_map.mpr ⟨e,(hMem e).mpr ⟨k,he⟩,rfl⟩⟩
  obtain ⟨f,hf,hj⟩ := Classical.choose_spec (chooseK j)
  have heq : f=e := Sum.inl.inj hj
  subst f
  have hi := hOnce _ _ e hf he
  have hh := congrFun hz j
  change z.1 (.inl e)=c (Classical.choose (chooseK j)) at hh
  exact hh.trans (congrArg c hi)

#print axioms triangle_eval_option_keys

#print axioms collapse_cycle
#print axioms internal_eval_without_label
#print axioms triangle_eval_range
end
end Kuratowski.LabelContraction
