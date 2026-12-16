import OmegaTrace
import Kuratowski.BGFullC3

/-! Exact C3 and original graph clean path IDs for an external component of
an actual Kuratowski subdivision, with no auxiliary clique IDs in the rows. -/
namespace Kuratowski.CoreBridges.Omega.Trace
open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open FrameAdapter LabelContraction BinaryCycles

universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (X : Subdivision k.graph G) (F : Finset E) (C : Component X F)

omit [Fintype V] [LinearOrder V] in
private theorem eq_if_joins_same_ends (hG : G.IsSimple)
    {e f : E} {a b : V} (he : G.Joins e a b) (hf : G.Joins f a b) : e=f := by
  apply hG.2 (ff:=f)
  rcases hf with h|h
  · rwa [h]
  · rw [h]
    exact he.symm

omit [LinearOrder V] in
theorem frame_foot_injective (hG : G.IsSimple) : Function.Injective (frame X F C).foot := by
  intro f g h
  have ha : f.inner.val=g.inner.val := congrArg (fun p => p.1.val.val) h
  have hb : f.label.val=g.label.val := congrArg (fun p => p.2.val) h
  have hg := g.joins
  rw [←ha,←hb] at hg
  exact foot_id_inj X F C (Subtype.ext (eq_if_joins_same_ends hG f.joins hg))

theorem frame_full_simple (hG : G.IsSimple) : (full (frame X F C)).IsSimple := by
  refine ⟨full_loops_absent X F C hG.1,?_⟩
  intro i j h
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · have hh : (frame X F C).inside.Joins i ((frame X F C).inside.ends j).1
        ((frame X F C).inside.ends j).2 := by
      rcases h with h|h
      · exact Or.inl (Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
                              (Sum.inl.inj (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
                              (Sum.inl.inj (congrArg Prod.snd h)))
    exact congrArg Sum.inl ((inside_simple X F C hG).2 hh)
  · rcases h with h|h
    · have hh := congrArg Prod.snd h
      cases hh
    · have hh := congrArg Prod.fst h
      cases hh
  · rcases h with h|h
    · have hh := congrArg Prod.snd h
      cases hh
    · have hh := congrArg Prod.fst h
      cases hh
  · rcases h with h|h
    · have hh := congrArg Prod.snd h
      cases hh
    · have hh := congrArg Prod.snd h
      cases hh
  · rcases h with h|h
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (frame_foot_injective X F C hG (Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
          (Sum.inr.inj (congrArg Prod.snd h))))
    · have hh := congrArg Prod.fst h
      cases hh
  · rcases h with h|h
    · have hh := congrArg Prod.fst h
      cases hh
    · have hh := congrArg Prod.fst h
      cases hh
  · rcases h with h|h
    · have hh := congrArg Prod.fst h
      cases hh
    · have hh := congrArg Prod.fst h
      cases hh
  · rcases h with h|h
    · have hh := congrArg Prod.fst h
      cases hh
    · have hh := congrArg Prod.snd h
      cases hh
  · rcases h with h|h
    · exact congrArg (Sum.inr ∘ Sum.inr)
        (Subtype.ext (Prod.ext (Sum.inr.inj (congrArg Prod.fst h))
          (Sum.inr.inj (congrArg Prod.snd h))))
    · have h₁ : i.1.1=j.1.2 := Sum.inr.inj (congrArg Prod.fst h)
      have h₂ : i.1.2=j.1.1 := Sum.inr.inj (congrArg Prod.snd h)
      have hi := i.2
      rw [h₁,h₂] at hi
      exact (lt_asymm hi j.2).elim

omit [Fintype V] [LinearOrder V] in
private theorem component_has_interior : Nonempty (InsideV X F C) := by
  obtain ⟨r,hr⟩ := Quotient.exists_rep C
  exact ⟨⟨r,hr⟩⟩

theorem omega_gram_exact (chord : E → Prop)
    (hConn : ConnectedAfterTwo G F) (hG : G.IsSimple) :
    let := feetFintype X F C
    let : Fintype (InsideV X F C) := Fintype.ofFinite _
    let : Fintype (InsideE X F C) := Fintype.ofFinite _
    C3Gram (frame X F C)=C3Target (frame X F C) := by
  let := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  obtain ⟨_,hc,hcard,hu⟩ := analytic_inputs X F C chord hConn hG
  obtain ⟨r⟩ := component_has_interior X F C
  have h := c3_full (frame X F C) (frame_full_simple X F C hG) hc hu r hcard
  exact h.trans (congrArg₂ (fun d q => @C3Target _ _ _ _ (frame X F C) d q)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Each row knows the true labelled original endpoints, has no other label
on it, and retains exact physical edge identities, not merely branch names. -/
def NativeClean (chord : E → Prop) : Set (TraceCoord X F C → F₂) :=
  {z | ∃ (s t : LabelV X F C) (P : G.Path s.val t.val) (S : Finset (TraceCoord X F C)),
      s≠t ∧ z=indicator S ∧ P.edges=S.map (coordinateEmbed X F C) ∧
      P.edges⊆pieceEdges X F chord (.outside C) ∧ (∀ x,P.Interior x → BelongsTo X F C x)}

theorem native_clean_iff (chord : E → Prop) {z : TraceCoord X F C → F₂} :
    z∈NativeClean X F C chord ↔ z∈CleanTrace (frame X F C) := by
  constructor
  · rintro ⟨s,t,Q,S,_,rfl,hQ,hE,hV⟩
    obtain ⟨T,hT,h'⟩ := actual_path_to_cleanTrace X F C Q chord hE hV
    have hh := (Finset.map_injective (coordinateEmbed X F C)) (h'.trans hQ)
    exact hh ▸ hT
  · intro h
    obtain ⟨s,t,Q,S,hz,hQ,hE,hV⟩ := cleanTrace_realization X F C chord h
    exact ⟨s,t,Q,S,fun hh => Q.endpoints_ne (congrArg Subtype.val hh),hz,hQ,hE,hV⟩

theorem omega_native_gram (chord : E → Prop) (hConn : ConnectedAfterTwo G F) (hG : G.IsSimple) :
    let := feetFintype X F C
    let : Fintype (InsideV X F C) := Fintype.ofFinite _
    let : Fintype (InsideE X F C) := Fintype.ofFinite _
    Submodule.span F₂ (PortCoordinates.square '' NativeClean X F C chord) = C3Target (frame X F C) := by
  let := feetFintype X F C
  let : Fintype (InsideV X F C) := Fintype.ofFinite _
  let : Fintype (InsideE X F C) := Fintype.ofFinite _
  have hs : NativeClean X F C chord=CleanTrace (frame X F C) := Set.ext (fun _ => native_clean_iff X F C chord)
  rw [hs]
  exact omega_gram_exact X F C chord hConn hG

theorem omega_native_gram_by_paths (chord : E → Prop)
    (hConn : NativeDeletion.ConnectedByPaths G F) (hG : G.IsSimple) :
    let := feetFintype X F C
    let : Fintype (InsideV X F C) := Fintype.ofFinite _
    let : Fintype (InsideE X F C) := Fintype.ofFinite _
    Submodule.span F₂ (PortCoordinates.square '' NativeClean X F C chord) = C3Target (frame X F C) :=
  omega_native_gram X F C chord (NativeDeletion.connectedAfterTwo hConn) hG

#print axioms frame_full_simple
#print axioms omega_gram_exact
#print axioms native_clean_iff
#print axioms omega_native_gram_by_paths
end
end Kuratowski.CoreBridges.Omega.Trace
