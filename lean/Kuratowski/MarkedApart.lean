import Kuratowski.MarkedPlan

/-! Exterior links belonging to different parts have both disjoint
edges and disjoint interiors. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k)

def resident : P.Part → V → Prop
  | .inl C => BelongsTo P.D F C
  | .inr _ => fun _ => False

theorem resident_apart {i j : P.Part} (d : i ≠ j) {z : V}
    (hi : P.resident i z) (hj : P.resident j z) : False := by
  rcases i with C|e
  · rcases j with D|f
    · obtain ⟨_,hc⟩ := hi
      obtain ⟨_,hd⟩ := hj
      exact d (congrArg Sum.inl (hc.symm.trans hd))
    · exact hj
  · exact hi

theorem extra_direct (e : P.Extra) :
    ∃ B : G.Path (P.lo e).val (P.hi e).val, B.edges={e.val} ∧ ∀ z, ¬B.Interior z := by
  have move {s t : V} (h : G.ends e.val=(s,t)) :
      ∃ B : G.Path s t, B.edges={e.val} ∧ ∀ z, ¬B.Interior z := by
    have H : ∃ B : G.Path (G.ends e.val).1 (G.ends e.val).2, B.edges={e.val} ∧ ∀ z, ¬B.Interior z :=
      ⟨G.oneEdge _ (P.simple.1 _),G.oneEdge_edges _ _,G.oneEdge_noInterior _ _⟩
    rw [h] at H
    exact H
  rcases P.extra_joins e with h|h
  · exact move h
  · obtain ⟨B,hB,hi⟩ := move h
    exact ⟨B.reverse,B.reverse_edges.trans hB,fun z hz => hi z ((B.reverse_interior z).mp hz)⟩

theorem trace_resident (r : P.Thread) :
    ∃ A : G.Path (P.source r).val (P.target r).val, A.edges=P.trace r ∧
       Outside P.D A ∧ ∀ z,A.Interior z → P.resident (P.componentOf r) z := by
  have hd := (P.trace_link r).disjoint
  rcases r with ⟨C,l⟩|e
  · obtain ⟨A,hA,_,hi⟩ := (P.alloc C).oriented l
    refine ⟨A,hA,⟨?_,fun z hz j i heq =>
      no_core_in_component P.D F C ⟨j,i,heq⟩ (hi z hz)⟩,hi⟩
    rw [hA]; exact hd
  · obtain ⟨A,hA,hn⟩ := P.extra_direct e
    refine ⟨A,hA,⟨?_,fun z hz => (hn z hz).elim⟩,fun z hz => (hn z hz).elim⟩
    rw [hA]; exact hd

theorem separate (r s : P.Thread) (d : P.componentOf r ≠ P.componentOf s) :
    ∃ (A : G.Path (P.source r).val (P.target r).val)
      (B : G.Path (P.source s).val (P.target s).val),
    A.edges=P.trace r ∧ B.edges=P.trace s ∧ Outside P.D A ∧ Outside P.D B ∧
    Disjoint A.edges B.edges ∧ ∀ z, A.Interior z → ¬ B.Interior z := by
  obtain ⟨A,ha,oa,ra⟩ := P.trace_resident r
  obtain ⟨B,hb,ob,rb⟩ := P.trace_resident s
  refine ⟨A,B,ha,hb,oa,ob,?_,fun z hx hy => P.resident_apart d (ra z hx) (rb z hy)⟩
  rw [ha,hb]
  exact Disjoint.mono (P.trace_zone r) (P.trace_zone s) (P.apart d)

#print axioms separate
end
end Kuratowski.OnePart.Plan
