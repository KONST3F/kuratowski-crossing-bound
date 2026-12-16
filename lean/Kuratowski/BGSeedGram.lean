import Kuratowski.BGFrame
import Kuratowski.C3NativeBase

namespace Kuratowski.UnitRouting.Stage
open Split LabelContraction
open scoped Classical
universe u v
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type u} {E : Type v} [LinearOrder V] [Fintype E]
variable {G : Graph V E} {R U₀ : Finset V} {r : V}
variable (hr : r∉R) (hrU : r∈U₀) (hR : 3≤R.card) (hG : G.IsSimple)
variable (hc : CompleteTerminals G R) (F : RootFan G R r)

abbrev FrameSeed := BGSeed G R U₀ r hr hrU hR hG hc F
abbrev SeedS := FrameSeed hr hrU hR hG hc F

theorem seed_label_exact (c : ↥R) : (SeedS hr hrU hR hG hc F).label c = .inl ⟨c⟩ := by
  apply (SeedS hr hrU hR hG hc F).embed.branch.injective
  exact (SeedS hr hrU hR hG hc F).label_branch c

def seedFrameCenter : MarkedFrame.Interior (SeedS hr hrU hR hG hc F).label :=
  ⟨.inr (),((SeedS hr hrU hR hG hc F).ordinary_iff _).mpr hr⟩

theorem seed_only_center (a : MarkedFrame.Interior (SeedS hr hrU hR hG hc F).label) :
    a = seedFrameCenter hr hrU hR hG hc F := by
  apply Subtype.ext
  let k : ULift.{v} ↥R ⊕ Unit := a.1
  cases h : k with
  | inl t =>
    have hphys : (SeedS hr hrU hR hG hc F).embed.branch a.1∈R := by
      change (SeedS hr hrU hR hG hc F).embed.branch k∈R
      rw [h]
      exact t.down.2
    exact (((SeedS hr hrU hR hG hc F).ordinary_iff _).mp a.2 hphys).elim
  | inr t =>
    cases t
    exact h

theorem seed_no_internal : IsEmpty
    (MarkedFrame.Internal (SeedS hr hrU hR hG hc F).graph (SeedS hr hrU hR hG hc F).label) := by
  constructor
  intro e
  have h := seed_only_center hr hrU hR hG hc F ⟨_,e.2.1⟩
  have h' := seed_only_center hr hrU hR hG hc F ⟨_,e.2.2⟩
  exact (SeedS hr hrU hR hG hc F).simple.1 e.1
    ((congrArg Subtype.val h).trans (congrArg Subtype.val h').symm)

def seedFootID (i : Fin 3) : MarkedFrame.Feet
    (SeedS hr hrU hR hG hc F).graph (SeedS hr hrU hR hG hc F).label := by
  let A := SeedS hr hrU hR hG hc F
  refine ⟨.inr i,Or.inl ⟨(seedFrameCenter hr hrU hR hG hc F).2,?_⟩⟩
  intro h
  change MarkedFrame.Ordinary A.label (.inl ⟨F.target i⟩) at h
  apply h
  exact ⟨F.target i,seed_label_exact hr hrU hR hG hc F _⟩

def seedFrameFeet : Fin 3 ≃
    MarkedFrame.Feet (SeedS hr hrU hR hG hc F).graph (SeedS hr hrU hR hG hc F).label :=
  Equiv.ofBijective (seedFootID hr hrU hR hG hc F) (by
    constructor
    · intro a b hh
      exact Sum.inr.inj (congrArg Subtype.val hh)
    · intro e
      let k : ULift.{u} ↥(terminalEdges G R) ⊕ Fin 3 := e.1
      cases h : k with
      | inr i => exact ⟨i,Subtype.ext h.symm⟩
      | inl j =>
        let A := SeedS hr hrU hR hG hc F
        have hn : ∀ t : ULift.{v} ↥R, ¬MarkedFrame.Ordinary A.label (.inl t) :=
          fun t h => h ⟨t.down,seed_label_exact hr hrU hR hG hc F t.down⟩
        have hbad : ¬MarkedFrame.Ordinary A.label (A.graph.ends k).1 ∧
            ¬MarkedFrame.Ordinary A.label (A.graph.ends k).2 := by
          rw [h]
          exact ⟨hn _,hn _⟩
        exact (e.2.elim (fun h => hbad.1 h.1) (fun h => hbad.2 h.2)).elim)

theorem seed_foot_label (i : Fin 3) :
    ((SeedS hr hrU hR hG hc F).frame.foot (seedFrameFeet hr hrU hR hG hc F i)).2=F.target i := by
  let A := SeedS hr hrU hR hG hc F
  let f := seedFrameFeet hr hrU hR hG hc F i
  have h := MarkedFrame.foot_joins A.graph A.label f
  change A.graph.Joins (.inr i) (A.frame.foot f).1.1 (A.label (A.frame.foot f).2) at h
  have hl := seed_label_exact hr hrU hR hG hc F (A.frame.foot f).2
  rcases h with h | h
  · have hh := congrArg Prod.snd h
    change (Sum.inl ⟨F.target i⟩ : A.Node)=A.label (A.frame.foot f).2 at hh
    rw [hl] at hh
    exact (congrArg ULift.down (Sum.inl.inj hh)).symm
  · have hh := congrArg Prod.fst h
    change (Sum.inr () : A.Node)=A.label (A.frame.foot f).2 at hh
    rw [hl] at hh
    cases hh

theorem BGSeed.frame_gram :
    let A := SeedS hr hrU hR hG hc F
    let := A.edgeFinite
    let := A.nodeFinite
    let : Fintype (MarkedFrame.Internal A.graph A.label ⊕ MarkedFrame.Feet A.graph A.label) := Fintype.ofFinite _
    C3Gram A.frame = C3Target A.frame := by
  let A := SeedS hr hrU hR hG hc F
  let := A.edgeFinite
  let := A.nodeFinite
  let : Fintype (MarkedFrame.Internal A.graph A.label ⊕ MarkedFrame.Feet A.graph A.label) := Fintype.ofFinite _
  let : Fintype (MarkedFrame.Feet A.graph A.label) := Fintype.ofFinite _
  let : IsEmpty (MarkedFrame.Internal A.graph A.label) := seed_no_internal hr hrU hR hG hc F
  have hCenter (i : Fin 3) : (A.frame.foot (seedFrameFeet hr hrU hR hG hc F i)).1 =
      seedFrameCenter hr hrU hR hG hc F := seed_only_center hr hrU hR hG hc F _
  have hSep : Function.Injective (fun i => (A.frame.foot (seedFrameFeet hr hrU hR hG hc F i)).2) := by
    intro i j h
    change ((SeedS hr hrU hR hG hc F).frame.foot (seedFrameFeet hr hrU hR hG hc F i)).2 =
      ((SeedS hr hrU hR hG hc F).frame.foot (seedFrameFeet hr hrU hR hG hc F j)).2 at h
    rw [seed_foot_label,seed_foot_label] at h
    exact F.target.injective h
  exact three_native_gram A.frame _ _ hCenter hSep

#print axioms BGSeed.frame_gram
end
end Kuratowski.UnitRouting.Stage
