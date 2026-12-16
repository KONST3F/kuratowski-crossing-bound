import Kuratowski.CommonContour
import Kuratowski.MarkedCertificate
import Kuratowski.NodalTrip

/-! The two non-anchor legs determine the link through the component
tree. Even if a third attachment is needed, *any* third foot at the
anchor label works: no new outgoing leg can occur in the tripod. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Six.Fork
variable {D : Subdivision k.graph G} {x y z : V} {R : Finset E}
    (T : Fork D x y z R)

theorem one_foot {v : V} (hv : OnCore D v) {e f : E}
    (he : e ∈ T.tree.trace) (hf : f ∈ T.tree.trace)
    (h : G.Incident e v) (g : G.Incident f v) : e=f := by
  obtain ⟨i,hi⟩ := (T.tree.mem_trace e).mp he
  obtain ⟨j,hj⟩ := (T.tree.mem_trace f).mp hf
  have starts {a : E} (s : Fin 3) (ha : a ∈ (T.tree.arm s).edges)
      (hs : G.Incident a v) : TripodAttach.leaves x y z s = v := by
    obtain ⟨r,hr⟩ := (T.tree.arm s).incident_vertex ha hs
    by_cases h0 : r=0
    · rw [h0,(T.tree.arm s).first] at hr; exact hr
    · obtain ⟨b,l,hl⟩ := hv
      exact (T.out.2 s r h0 b l (hl.trans hr.symm)).elim
  have hi' := starts i hi h
  have hj' := starts j hj g
  have ij : i=j := by
    by_contra hn
    have hu := (T.tree.onlyCenter i j hn 0 0
      (((T.tree.arm i).first.trans hi').trans ((T.tree.arm j).first.trans hj').symm)).1
    exact Nat.ne_of_gt (T.tree.arm i).positive (congrArg Fin.val hu).symm
  subst j
  exact (T.tree.arm i).initial_incident_unique hi hj (hi'.symm ▸ h) (hi'.symm ▸ g)

end Six.Fork

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k) (C : P.Com) (l m : P.Out C)

theorem common_link (d : l.val.val.label ≠ m.val.val.label) :
    ∃ R : Finset E, Link P.D m.val.val.label.val l.val.val.label.val R ∧
      R ⊆ P.zone (.inl C) ∧ m.val.val.edge.val ∈ R ∧ l.val.val.edge.val ∈ R ∧
      ∀ n : P.Out C, n.val.val.edge.val ∈ R → n=l ∨ n=m := by
  have hn : l.val.val.label.val ≠ m.val.val.label.val := fun h => d (Subtype.ext h)
  let leg : Leg P.D F C m.val.val := ⟨l.val.val,fun h => d (congrArg Foot.label h)⟩
  obtain ⟨A,hA,hS,hI⟩ := native_path P.D F C (P.tree C) m.val.val (chord P.D) leg hn
  rw [generator_physical] at hA
  refine ⟨A.edges,Link.of_piece A hS hI,hS,?_,?_,?_⟩
  · rw [hA]
    exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · rw [hA]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · intro n h
    rw [hA] at h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
      exact (actualInternal_ne_foot P.D F C i n.val.val hi).elim
    rcases Finset.mem_insert.mp h with h|h
    · exact .inr (Subtype.ext (Subtype.ext (foot_id_inj P.D F C (Subtype.ext h))))
    · exact .inl (Subtype.ext (Subtype.ext (foot_id_inj P.D F C
        (Subtype.ext (Finset.mem_singleton.mp h)))))

theorem common_tripod {R : Finset E} (hm : m.val.val.edge.val ∈ R) (hl : l.val.val.edge.val ∈ R)
    (T : Six.Fork P.D m.val.val.label.val l.val.val.label.val (P.a C).label.val R)
    (n : P.Out C) (h : n.val.val.edge.val ∈ T.tree.trace) : n=l ∨ n=m := by
  have hit := n.val.val.joins.incident_right
  rcases T.touch n.val.val.label.property ⟨_,h,hit⟩ with e|e|e
  · have eq := T.one_foot n.val.val.label.property h (T.sub hm) hit
      (e.symm ▸ m.val.val.joins.incident_right)
    exact .inr (Subtype.ext (Subtype.ext (foot_id_inj _ _ _ (Subtype.ext eq))))
  · have eq := T.one_foot n.val.val.label.property h (T.sub hl) hit
      (e.symm ▸ l.val.val.joins.incident_right)
    exact .inl (Subtype.ext (Subtype.ext (foot_id_inj _ _ _ (Subtype.ext eq))))
  · exact (n.property e).elim

theorem common_ident {a : P.Pick} {s : P.Thread} (R S : Finset E)
    (hd : P.componentOf s ≠ .inl C) (pick : a (.inl C) = some m.val.val.edge.val)
    (sub : R ⊆ P.zone (.inl C)) (hl : l.val.val.edge.val ∈ R)
    (read : ∀ n : P.Out C, n.val.val.edge.val ∈ R → n=l ∨ n=m)
    (hs : IsKuratowski G S) (he : S \ P.D.edges = R ∪ P.trace s) :
    P.MixedProof a (P.out C l) s S := by
  have outside {t : P.Thread} (ht : P.edge t ∈ S) : P.edge t ∈ R ∨ P.edge t ∈ P.trace s := by
    apply Finset.mem_union.mp
    rw [← he]; exact Finset.mem_sdiff.mpr ⟨ht,P.zone_fresh (P.edge_zone t)⟩
  refine ⟨hs,by rw [he];exact Finset.union_subset_union sub (P.trace_zone _),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have h : l.val.val.edge.val ∈ S \ P.D.edges := by rw [he]; exact Finset.mem_union_left _ hl
    exact (Finset.mem_sdiff.mp h).1
  · intro t h ht
    rcases outside ht with hu|hu
    · rcases t with ⟨D,n⟩|f
      · have : D=C := Sum.inl.inj h
        subst D
        rcases read n hu with rfl|rfl
        · exact .inl rfl
        · exact .inr pick
      · contradiction
    · exact (hd ((congrArg P.componentOf (P.trace_read hu)).symm.trans h)).elim
  · have h : P.edge s ∈ S \ P.D.edges := by
      rw [he]; exact Finset.mem_union_right _ (P.trace_contains s)
    exact (Finset.mem_sdiff.mp h).1
  · intro t h ht
    rcases outside ht with hu|hu
    · exact (hd (h.symm.trans (P.zone_identifies (P.edge_zone t) (sub hu)))).elim
    · exact .inl (P.trace_read hu)

#print axioms common_ident
#print axioms common_tripod
#print axioms common_link
end Plan
end
end Kuratowski.OnePart
