import Kuratowski.SubdivisionTraceKernel

namespace Kuratowski.Subdivision
open scoped Classical
noncomputable section
universe u v u' v'
variable {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
variable {H : Graph U L} {G : Graph V E} (S : Subdivision H G)

theorem wire_between {a b : U} (l : L) (hl : H.Joins l a b) :
    ∃ Q : G.Path (S.branch a) (S.branch b),
      Q.edges=(S.wire l).edges ∧ ∀ x,Q.Interior x ↔ (S.wire l).Interior x := by
  rcases hl with h|h
  · have ha : S.branch (H.ends l).1=S.branch a := congrArg (fun x : U×U => S.branch x.1) h
    have hb : S.branch (H.ends l).2=S.branch b := congrArg (fun x : U×U => S.branch x.2) h
    exact ⟨(S.wire l).adjust ha hb,Graph.Path.adjust_edges _ _ _,Graph.Path.adjust_interior _ _ _⟩
  · have ha : S.branch (H.ends l).2=S.branch a := congrArg (fun x : U×U => S.branch x.2) h
    have hb : S.branch (H.ends l).1=S.branch b := congrArg (fun x : U×U => S.branch x.1) h
    exact ⟨(S.wire l).reverse.adjust ha hb,
      (Graph.Path.adjust_edges _ _ _).trans (Graph.Path.reverse_edges _),
      fun x => (Graph.Path.adjust_interior _ _ _ _).trans (Graph.Path.reverse_interior _ _)⟩

private theorem adjust_path_length {a b a' b' : U} (P : H.Path a b) (ha : a=a') (hb : b=b') :
    (P.adjust ha hb).length=P.length := by subst a'; subst b'; rfl

private theorem liftNativeAux (n : ℕ) {a b : U} (P : H.Path a b) (hN : P.length=n) :
    ∃ Q : G.Path (S.branch a) (S.branch b),
      Q.edges = P.edges.biUnion (fun e => (S.wire e).edges) ∧
      ∀ x,Q.Visits x → (∃ u, P.Visits u ∧ x=S.branch u) ∨
        ∃ e∈P.edges,(S.wire e).Interior x := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have hp := P.positive
    let i : Fin P.length := ⟨0,hp⟩
    let e := P.edge i
    have he : e∈P.edges := (P.mem_edges e).mpr ⟨i,rfl⟩
    let c := P.vertex i.succ
    have hi₀ : i.castSucc=0 := Fin.ext rfl
    have hh := P.adjacent i
    rw [hi₀,P.first] at hh
    by_cases hL : P.length=1
    · have hlast : i.succ=Fin.last P.length := Fin.ext (by change 1=P.length; omega)
      rw [hlast,P.last] at hh
      obtain ⟨R,hR,hRv⟩ := S.wire_between e hh
      have hPE : P.edges={e} := by
        ext f
        rw [Finset.mem_singleton]
        constructor
        · intro hf
          obtain ⟨j,hj⟩ := (P.mem_edges f).mp hf
          have hji : j=i := Fin.ext (by have hj := j.isLt; change j.val=0; omega)
          exact hj.symm.trans (congrArg P.edge hji)
        · exact fun h => h.symm ▸ he
      refine ⟨R,?_,?_⟩
      · rw [hR,hPE,Finset.singleton_biUnion]
      · intro x hx
        rcases R.visits_cases hx with hx|hx|hx
        · exact Or.inl ⟨a,P.visits_first,hx⟩
        · exact Or.inl ⟨b,P.visits_last,hx⟩
        · exact Or.inr ⟨e,he,(hRv x).mp hx⟩
    have hcut : i.succ<Fin.last P.length := by change 1<P.length; omega
    let P₀ := P.segment i.succ (Fin.last P.length) hcut
    let T := P₀.adjust rfl P.last
    have hTlen : T.length<n := by
      have h : T.length=P₀.length := adjust_path_length P₀ rfl P.last
      rw [h]
      change P.length-1 < n
      omega
    obtain ⟨R,hR,hRv⟩ := S.wire_between e hh
    obtain ⟨W,hW,hWv⟩ := ih T.length hTlen T rfl
    have Tvis (x : U) (hx : T.Visits x) : P.Visits x ∧ x≠a := by
      obtain ⟨k,hk⟩ := hx
      obtain ⟨l,hl⟩ := P₀.adjust_vertex rfl P.last k
      obtain ⟨j,hj,_,hj'⟩ := P.segment_vertex i.succ (Fin.last P.length) hcut l
      have h := hj'.trans (hl.trans hk)
      refine ⟨⟨j,h⟩,?_⟩
      intro hxa
      have hh := congrArg Fin.val (P.vertex.injective (h.trans (hxa.trans P.first.symm)))
      change j.val=0 at hh
      have hp : 1≤j.val := hj
      omega
    have Tedge (f : L) : f∈T.edges ↔ f∈P.edges ∧ f≠e := by
      rw [show T.edges = P₀.edges from Graph.Path.adjust_edges _ _ _]
      constructor
      · intro hf
        obtain ⟨j,hj⟩ := (P₀.mem_edges f).mp hf
        let l := Graph.Ramp.segE P i.succ (Fin.last P.length) j
        have hl : P.edge l=f := hj
        refine ⟨(P.mem_edges f).mpr ⟨l,hl⟩,?_⟩
        intro hfe
        have hh := congrArg Fin.val (P.edge.injective (hl.trans hfe))
        change 1+j.val=0 at hh
        omega
      · rintro ⟨hf,hn⟩
        obtain ⟨j,hj⟩ := (P.mem_edges f).mp hf
        have hji : j.val≠0 := fun h =>
          hn (hj.symm.trans (congrArg P.edge (Fin.ext h : j=i)))
        let l : Fin P₀.length := ⟨j.val-1,by
          change j.val-1<P.length-1
          have hj := j.isLt
          omega⟩
        apply (P₀.mem_edges f).mpr
        refine ⟨l,?_⟩
        change P.edge (Graph.Ramp.segE P i.succ (Fin.last P.length) l)=f
        have hl : Graph.Ramp.segE P i.succ (Fin.last P.length) l=j := Fin.ext (by
          change 1+(j.val-1)=j.val
          omega)
        rwa [hl]
    have hOverlap (x : V) (hr : R.Visits x) (hw : W.Visits x) : x=S.branch c := by
      rcases R.visits_cases hr with hr|hr|hr
      · rcases hWv x hw with ⟨u,hu,hu'⟩|⟨f,hf,hfx⟩
        · exact ((Tvis u hu).2 (S.branch.injective (hu'.symm.trans hr))).elim
        · exact (S.interior_avoids_branch f a (hr ▸ hfx)).elim
      · exact hr
      · rcases hWv x hw with ⟨u,_,rfl⟩|⟨f,hf,hfx⟩
        · exact (S.interior_avoids_branch e u ((hRv _).mp hr)).elim
        · exact (S.internal_disjoint e f (Ne.symm (Tedge f |>.mp hf).2) x ((hRv _).mp hr) hfx).elim
    let jn := Graph.Path.onlyJoin_of_common R W hOverlap
    let dis := Graph.Path.disjoint_edges_of_common R W (S.branch c) hOverlap
    let Q := R.appendDisjoint W jn dis
    have hPE : P.edges=insert e T.edges := by
      ext f
      simp only [Finset.mem_insert,Tedge]
      constructor
      · intro hf
        by_cases he : f=e
        · exact Or.inl he
        · exact Or.inr ⟨hf,he⟩
      · rintro (rfl|⟨hf,_⟩)
        · exact he
        · exact hf
    refine ⟨Q,?_,?_⟩
    · unfold Q
      rw [Graph.Path.appendDisjoint_edges,hR,hW,hPE,Finset.biUnion_insert]
    · intro x hx
      rcases Graph.Path.append_visits _ _ _ _ hx with hr|hw
      · rcases R.visits_cases hr with hx|hx|hx
        · exact Or.inl ⟨a,P.visits_first,hx⟩
        · exact Or.inl ⟨c,⟨i.succ,rfl⟩,hx⟩
        · exact Or.inr ⟨e,he,(hRv x).mp hx⟩
      · rcases hWv x hw with ⟨u,hu,hx⟩|⟨f,hf,hx⟩
        · exact Or.inl ⟨u,(Tvis u hu).1,hx⟩
        · exact Or.inr ⟨f,(Tedge f |>.mp hf).1,hx⟩

/-- Lift an old path through the actual wire sequence of a subdivision. The
support is the exact union, with a precise classification of every lifted vertex. -/
theorem liftNative {a b : U} (P : H.Path a b) :
    ∃ Q : G.Path (S.branch a) (S.branch b),
      Q.edges = P.edges.biUnion (fun e => (S.wire e).edges) ∧
      ∀ x,Q.Visits x → (∃ u,P.Visits u ∧ x=S.branch u) ∨
        ∃ e∈P.edges,(S.wire e).Interior x :=
  S.liftNativeAux P.length P rfl

end
end Kuratowski.Subdivision

namespace Kuratowski.LabelContraction
open scoped Classical
noncomputable section
open BinaryCycles
universe u v e w u' v' e' w'
variable {U : Type u} {C : Type v} {E : Type e} {F : Type w}
variable {U' : Type u'} {C' : Type v'} {E' : Type e'} {F' : Type w'}
variable [LinearOrder C] [LinearOrder C']
variable (D : Frame U C E F) (D' : Frame U' C' E' F')
variable [Fintype (E ⊕ F)]

/-- A complete real-edge lift is inherited from the actual full subdivision.
The two representations of each wire must agree, and the full subdivision
preserves the label set exactly. -/
theorem clean_trace_lift_of_full_subdivision
    (SF : Subdivision (full D) (full D')) (SM : Subdivision (merged D) (merged D'))
    (label : C → C') (hLabel : ∀ c, SF.branch (.inr c)=.inr (label c))
    (honto : Function.Surjective label)
    (hWire : ∀ e : E ⊕ F, (SF.wire ((expandMerged (C:=C)) e)).edges =
      (SM.wire e).edges.map (expandMerged (C:=C')))
    (z : (E ⊕ F) → F₂) (hz : z∈CleanTrace D) :
    SM.copyEdges z ∈ CleanTrace D' := by
  obtain ⟨c,d,P,R,hP,hR,rfl⟩ := hz
  obtain ⟨Q,hQ,hQv⟩ := SF.liftNative P
  let Q' := Q.adjust (hLabel c) (hLabel d)
  let T := R.biUnion (fun e => (SM.wire e).edges)
  rw [SM.copy_indicator]
  refine ⟨label c,label d,Q',T,?_,?_,rfl⟩
  · intro x hx
    cases hxx : x with
    | inl u => exact ⟨u,rfl⟩
    | inr l =>
      have hint : Q.Interior x := (Graph.Path.adjust_interior _ _ _ _).mp hx
      obtain ⟨b,hb⟩ := honto l
      have hx' : x=SF.branch (.inr b) := hxx.trans ((congrArg Sum.inr hb.symm).trans (hLabel b).symm)
      rcases hQv x (Q.visits_of_interior hint) with ⟨u,hu,hu'⟩|⟨j,hj,hintWire⟩
      · have he : u=.inr b := SF.branch.injective (hu'.symm.trans hx')
        rw [he] at hu
        rcases P.visits_cases hu with hp|hp|hp
        · exact ((Graph.Path.interior_ne_start Q hint) (hu'.trans ((congrArg SF.branch he).trans (congrArg SF.branch hp)))).elim
        · exact ((Graph.Path.interior_ne_end Q hint) (hu'.trans ((congrArg SF.branch he).trans (congrArg SF.branch hp)))).elim
        · obtain ⟨u,hu⟩ := hP _ hp
          contradiction
      · exact (SF.interior_avoids_branch j (.inr b) (hx' ▸ hintWire)).elim
  · rw [show Q'.edges=Q.edges from Graph.Path.adjust_edges _ _ _,hQ,hR]
    let : DecidableEq (FullEdge (C:=C') (E:=E') (F:=F')) := Classical.decEq _
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hi
      rw [hWire] at he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_map.mpr ⟨j,Finset.mem_biUnion.mpr ⟨l,hl,hj⟩,rfl⟩
    · intro he
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨l,hl,hj⟩ := Finset.mem_biUnion.mp hj
      refine Finset.mem_biUnion.mpr ⟨(expandMerged (C:=C)) l,Finset.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
      rw [hWire]
      exact Finset.mem_map.mpr ⟨j,hj,rfl⟩

end
end Kuratowski.LabelContraction
#print axioms Kuratowski.Subdivision.liftNative
#print axioms Kuratowski.LabelContraction.clean_trace_lift_of_full_subdivision

