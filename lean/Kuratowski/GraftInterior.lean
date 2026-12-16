import Kuratowski.MarkedApart
import Kuratowski.SupportBook

/-! Literal physical incidence in a tree-notch insertion.  Markers are
empty, bands use the tree edges, stubs are the remaining internal
half-edges and non-anchor feet, and the root port is the anchor foot. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch RootedNotch Rotation PlanarizationSeed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F k) (C : P.Com)

abbrev Stubs := PhysicalStub P.D F C (P.tree C) (P.a C)
abbrev Tok := RootedNotch.Token (P.tree C) (S:=P.Stubs C)

def tokenColour : P.Tok C → Option F
  | .inl _ => none
  | .inr (.inl (e,_)) => some e.val.val
  | .inr (.inr (.inl (.inl (e,_)))) => some e.val.val
  | .inr (.inr (.inl (.inr f))) => some f.val.edge
  | .inr (.inr (.inr _)) => some (P.a C).edge

def tokenVertex (t : P.Tok C) : V :=
  (owner (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
    (rootOwner P.D F C (P.a C)) t).val.val

theorem token_root :
    P.tokenColour C (rootPort (P.tree C)) = some (P.a C).edge ∧
    P.tokenVertex C (rootPort (P.tree C)) = (P.a C).inner.val := ⟨rfl,rfl⟩

theorem token_stub (s : P.Stubs C) :
    (P.tokenColour C (stub (P.tree C) s)).map Subtype.val =
      some (physicalHalf P.D F C (P.tree C) (P.a C) s).1 ∧
    P.tokenVertex C (stub (P.tree C) s) =
      halfEnd (G:=G) (physicalHalf P.D F C (P.tree C) (P.a C) s).1
        (physicalHalf P.D F C (P.tree C) (P.a C) s).2 :=
  ⟨by rcases s with (⟨e,b⟩|f) <;> rfl,stub_owner_exact _ _ _ _ _ s⟩

theorem token_paired (p : P.Tok C × P.Tok C) (hp : p ∈ bands (P.tree C)) :
    ∃ e : F, P.tokenColour C p.1 = some e ∧ P.tokenColour C p.2 = some e ∧
      (G.ends e.val) = (P.tokenVertex C p.1,P.tokenVertex C p.2) ∧
      P.tokenVertex C p.1 ≠ P.tokenVertex C p.2 := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨e.val.val,rfl,rfl,rfl,P.simple.1 _⟩

theorem token_unpaired (t : P.Tok C) (hc : P.tokenColour C t ≠ none)
    (hu : t ∉ pairedDarts (bands (P.tree C))) :
    t=rootPort (P.tree C) ∨ ∃ s : P.Stubs C, t=stub (P.tree C) s := by
  rcases t with (v|⟨e,b⟩|s|⟨⟩)
  · exact (hc rfl).elim
  · apply (hu _).elim
    refine List.mem_flatMap.mpr ⟨_,band_mem (P.tree C) e,?_⟩
    cases b
    · exact .head _
    · exact List.mem_cons.mpr (.inr (.head _))
  · exact .inr ⟨s,rfl⟩
  · exact .inl rfl

theorem token_port (s : P.Stubs C) :
    physicalHalf P.D F C (P.tree C) (P.a C) s ∈ P.ports C := by
  rcases s with ⟨e,b⟩ | f
  · exact (physicalPorts_exact P.D F C (P.tree C) (P.a C) P.simple.1 _ _).mpr
      (.inl ⟨e.val,rfl,e.property⟩)
  · exact (physicalPorts_exact P.D F C (P.tree C) (P.a C) P.simple.1 _ _).mpr
      (.inr ⟨f.val,rfl,f.property,rfl⟩)

theorem token_port_iff (p : E × Bool) :
    p ∈ P.ports C ↔ ∃! s : P.Stubs C, physicalHalf P.D F C (P.tree C) (P.a C) s=p := by
  constructor
  · intro hp
    obtain ⟨s,_,hs⟩ := List.mem_map.mp hp
    exact ⟨s,hs,fun t ht => half_injective _ _ _ _ _ (ht.trans hs.symm)⟩
  · rintro ⟨s,rfl,_⟩
    exact P.token_port C s

private def tokenInternal (i : InsideE P.D F C) (b : Bool) : P.Tok C :=
  if h : i ∈ (P.tree C).edges then dart (P.tree C) ⟨i,h⟩ b
  else stub (P.tree C) (.inl (⟨i,h⟩,b))

private def tokenFoot (f : Foot P.D F C) : P.Tok C :=
  if h : f=P.a C then rootPort (P.tree C)
  else stub (P.tree C) (.inr ⟨f,h⟩)

private theorem tokenInternal_spec (i : InsideE P.D F C) (b : Bool) :
    P.tokenColour C (P.tokenInternal C i b) = some i.val ∧
    P.tokenVertex C (P.tokenInternal C i b) = halfEnd (G:=G) i.val.val b := by
  unfold tokenInternal
  split <;> cases b <;> exact ⟨rfl,rfl⟩

private theorem tokenFoot_spec (f : Foot P.D F C) :
    P.tokenColour C (P.tokenFoot C f) = some f.edge ∧
    P.tokenVertex C (P.tokenFoot C f) = f.inner.val := by
  unfold tokenFoot
  split
  · subst f; exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem token_exhaust (t : P.Tok C) (hc : P.tokenColour C t ≠ none) :
    (∃ (i : InsideE P.D F C) (b : Bool), t=P.tokenInternal C i b) ∨
    (∃ f : Foot P.D F C, t=P.tokenFoot C f) := by
  rcases t with (v|⟨e,b⟩|(⟨e,b⟩|f)|⟨⟩)
  · exact (hc rfl).elim
  · exact .inl ⟨e.val,b,by rw [tokenInternal,dite_eq_left e.property];rfl⟩
  · exact .inl ⟨e.val,b,by rw [tokenInternal,dite_eq_right e.property];rfl⟩
  · exact .inr ⟨f.val,by rw [tokenFoot,dite_eq_right f.property];rfl⟩
  · exact .inr ⟨P.a C,by rw [tokenFoot,dite_eq_left rfl];rfl⟩

private theorem token_unique (t u : P.Tok C) (ht : P.tokenColour C t ≠ none)
    (h : P.tokenColour C t=P.tokenColour C u) (hv : P.tokenVertex C t=P.tokenVertex C u) :
    t=u := by
  have hu : P.tokenColour C u ≠ none := h ▸ ht
  rcases P.token_exhaust C t ht with (⟨i,b,rfl⟩|⟨f,rfl⟩) <;>
    rcases P.token_exhaust C u hu with (⟨j,c,rfl⟩|⟨g,rfl⟩)
  · rw [(P.tokenInternal_spec C i b).1,(P.tokenInternal_spec C j c).1] at h
    obtain rfl : i=j := Subtype.ext (Option.some.inj h)
    rw [(P.tokenInternal_spec C i b).2,(P.tokenInternal_spec C i c).2] at hv
    cases b <;> cases c
    · rfl
    · exact (P.simple.1 _ hv).elim
    · exact (P.simple.1 _ hv.symm).elim
    · rfl
  · rw [(P.tokenInternal_spec C i b).1,(P.tokenFoot_spec C g).1] at h
    exact (actualInternal_ne_foot _ _ _ i g (congrArg Subtype.val (Option.some.inj h))).elim
  · rw [(P.tokenFoot_spec C f).1,(P.tokenInternal_spec C j c).1] at h
    exact (actualInternal_ne_foot _ _ _ j f (congrArg Subtype.val (Option.some.inj h.symm))).elim
  · rw [(P.tokenFoot_spec C f).1,(P.tokenFoot_spec C g).1] at h
    exact congrArg (P.tokenFoot C) (foot_id_inj _ _ _ (Option.some.inj h))

private theorem token_incident (t : P.Tok C) (e : F) (h : P.tokenColour C t=some e) :
    G.Incident e.val (P.tokenVertex C t) := by
  rcases P.token_exhaust C t (by simp [h]) with ⟨i,b,rfl⟩|⟨f,rfl⟩
  · rw [(P.tokenInternal_spec C i b).1] at h
    rw [← Option.some.inj h,(P.tokenInternal_spec C i b).2]
    cases b
    · exact .inl rfl
    · exact .inr rfl
  · rw [(P.tokenFoot_spec C f).1] at h
    rw [← Option.some.inj h,(P.tokenFoot_spec C f).2]
    exact f.joins.incident_left

private theorem token_exists (v : InsideV P.D F C) (e : F)
    (h : G.Incident e.val v.val.val) :
    ∃ t : P.Tok C, P.tokenColour C t=some e ∧ P.tokenVertex C t=v.val.val := by
  have he := (exact_outside_piece P.D F (chord P.D) C e.val).mpr
    ⟨e.property,v.val,h,v.property⟩
  obtain ⟨i,hi⟩ := coordinate_rep P.D F C (chord P.D) he
  cases i with
  | inl i =>
    obtain rfl : i.val=e := Subtype.ext hi
    rcases h with h|h
    · exact ⟨P.tokenInternal C i false,(P.tokenInternal_spec C i false).1,
        (P.tokenInternal_spec C i false).2.trans h⟩
    · exact ⟨P.tokenInternal C i true,(P.tokenInternal_spec C i true).1,
        (P.tokenInternal_spec C i true).2.trans h⟩
  | inr f =>
    obtain rfl : f.edge=e := Subtype.ext hi
    refine ⟨P.tokenFoot C f,(P.tokenFoot_spec C f).1,(P.tokenFoot_spec C f).2.trans ?_⟩
    have d : f.label.val≠v.val.val := fun H => v.val.property (H ▸ f.label.property)
    rcases f.joins with hf|hf <;> unfold Graph.Incident at h <;> rw [hf] at h
    · exact h.resolve_right d
    · exact h.resolve_left d

theorem token_hits [Fintype (InsideV P.D F C)] [Fintype (P.Stubs C)]
    (v : InsideV P.D F C) (e : F) :
    TaggedVertices.hits F (P.tokenColour C) e
      (RootedNotch.word (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
        (rootOwner P.D F C (P.a C)) v) =
      (if (G.ends e.val).1=v.val.val then 1 else 0) +
      (if (G.ends e.val).2=v.val.val then 1 else 0) := by
  let : DecidableEq (InsideV P.D F C) := fun _ _ => Classical.propDecidable _
  let own := owner (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
    (rootOwner P.D F C (P.a C))
  have own_iff (t : P.Tok C) : own t=v ↔ P.tokenVertex C t=v.val.val :=
    ⟨fun h => congrArg (fun w : InsideV P.D F C => w.val.val) h,
     fun h => Subtype.ext (Subtype.ext h)⟩
  rw [TaggedVertices.hits,RootedNotch.word,Finset.sum_map_toList,← Finset.card_filter,
    Finset.filter_filter]
  by_cases h : G.Incident e.val v.val.val
  · have one :
        (if (G.ends e.val).1=v.val.val then 1 else 0) +
        (if (G.ends e.val).2=v.val.val then 1 else 0) = 1 := by
      rcases h with h|h
      · have d : (G.ends e.val).2≠v.val.val := fun H => P.simple.1 _ (h.trans H.symm)
        simp [h,d]
      · have d : (G.ends e.val).1≠v.val.val := fun H => P.simple.1 _ (H.trans h.symm)
        simp [h,d]
    rw [one,Finset.card_eq_one]
    obtain ⟨t,ht,hv⟩ := P.token_exists C v e h
    refine ⟨t,Finset.ext fun u => ?_⟩
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨_,hu,he⟩
      exact P.token_unique C u t (by simp [he]) (he.trans ht.symm) (((own_iff u).mp hu).trans hv.symm)
    · rintro rfl
      exact ⟨Finset.mem_univ _,(own_iff _).mpr hv,ht⟩
  · have h₁ : (G.ends e.val).1≠v.val.val := fun h' => h (.inl h')
    have h₂ : (G.ends e.val).2≠v.val.val := fun h' => h (.inr h')
    rw [ite_eq_right h₁,ite_eq_right h₂,Nat.zero_add,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    rintro t _ ⟨hv,he⟩
    exact h (((own_iff t).mp hv) ▸ P.token_incident C t e he)

#print axioms token_hits

end
end Kuratowski.OnePart.Plan
