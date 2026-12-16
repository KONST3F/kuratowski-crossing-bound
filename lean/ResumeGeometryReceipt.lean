import ResumeGeometryRoster
import Kuratowski.SupportBook

/-! Payment on the actual polygonal drawing. The budget of the
abstract route problem is the sum of the pre-existing crossings and
the local alternating pairs, not a budget for a guessed planarization. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical PlanarizationSeed SupportCuts PL.FragmentRecovery
noncomputable section

variable {α R K Z V E : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem fee_get (φ : α → Z) (wt : Z → ℕ) (u : FaceBook α) :
    fee φ wt u = ∑ i : Fin u.length, toll φ wt (u.get i) := by
  have H := List.sum_ofFn (f:=toll φ wt ∘ u.get)
  rw [← List.map_ofFn,List.ofFn_get] at H
  exact H

omit [DecidableEq α] in
theorem toll_eq {φ : α → Z} {wt : Z → ℕ} {u : List α} {a b : Z} (h : u.map φ = [a,b,a,b]) :
    toll φ wt u = wt a * wt b := by
  obtain ⟨x,v,rfl,rfl,hv⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨y,_,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp hv
  rfl

namespace Blueprint
variable {G : Graph V E} {F : Finset E} {W : Rooms α R K (Option F)} (P : Blueprint W)

def Occupied : Prop := ∀ d ∈ P.vertices.flatten, W.colour d ≠ none →
  d ∈ pairedDarts P.base ∨ ∃ r ∈ P.rows, d ∈ pairedDarts (W.room r).pairs

theorem present_all (ho : P.Occupied) {x} (hx : x ∈ P.vs.flatten) (hc : W.dye x ≠ none) :
    x ∈ pairedDarts P.ps := by
  refine P.ps_iff.mpr ?_
  rcases P.vs_iff.mp hx with ⟨d,hd,rfl⟩|hi
  · rcases ho _ hd hc with h|h
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr ((W.links_old _ d).mpr h)
  · exact .inr (W.links_inner hi)

theorem assemble (A : Roster P.vs V) (H : Inscription G F W.dye A) (ho : P.Occupied) :
    ∃ D : Decorated G F, ∀ w : E → ℕ, D.bill w = fee W.dye (Pieces.ticket F w) A.joints := by
  obtain ⟨T,C,hp,⟨Q⟩⟩ := P.extract
  let N := A.names P.words_nodup
  let J := P.darts N hp
  have hshape (k : Fin A.joints.length) : Alternating F W.dye (A.joints.get k) :=
    H.joints _ (List.get_mem _ k)
  choose a b hab using hshape
  let L : TaggedVertices J V (Fin A.bends.length) A.joints.length := {
    tag := Equiv.refl _
    crossing_degree_four := by
      intro k
      have h := (hab k).1
      change (A.joints.get k).length = 4
      rw [← List.length_map W.dye,h]
      rfl
  }
  let U : L.Ledger G F := {
    exhaustive := N.cover
    colour := W.dye
    paired := fun i => (P.sound (List.get_mem _ i.val)).2
    covered := fun _ hx hc => P.dart_coverage N hp (P.present_all ho hx hc)
    original := H.mouth
    bend := fun i => H.bend _ (List.get_mem _ i)
    a := a
    b := b
    turns := fun k => (hab k).1
    distinct := fun k => (hab k).2
  }
  let D : Decorated G F := {
    α := W.Dart
    deq := inferInstance
    V₁ := A.Label
    E₁ := P.Link
    B := Fin A.bends.length
    finiteB := inferInstance
    m := A.joints.length
    H := P.graph N
    hH := P.loopless N
    F₁ := Finset.univ
    fs := P.vs
    tree := T
    chords := C
    book := Q
    darts := J
    tags := L
    read := U
  }
  refine ⟨D,fun w => ?_⟩
  rw [fee_get]
  exact Finset.sum_congr rfl fun k _ => (toll_eq (wt:=Pieces.ticket F w) (hab k).1).symm

variable (A : Roster P.vertices V)

def charge (w : E → ℕ) :=
  fee W.colour (Pieces.ticket F w) A.joints +
    (P.rows.map fun r => (W.room r).total W.colour (Pieces.ticket F w)).sum

theorem old_fee (wt : Option F → ℕ) : fee W.dye wt (A.joints.map (List.map W.old)) =
    fee W.colour wt A.joints := by
  rw [fee,fee,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro (_|⟨_,_|⟨_,_⟩⟩) _ <;> rfl

/-- Only chords on the unrefined boundary are supplied. The actual
crossing words, chord orientation, affected faces, spanning tree,
crossing graph, and resulting PL realization are all constructed. -/
theorem decorate (H : Inscription G F W.colour A) (ho : P.Occupied) (diff : P.Different) :
    ∃ D : Decorated G F, ∀ w : E → ℕ, D.bill w ≤ P.charge A w := by
  obtain ⟨D,h⟩ := P.assemble (P.supplement A) (P.extended A H diff) ho
  refine ⟨D,fun w => ?_⟩
  rw [h,charge]
  change fee W.dye _ (A.joints.map (List.map W.old) ++ W.inside P.rows) ≤ _
  rw [fee_append,P.old_fee]
  exact Nat.add_le_add (Nat.le_refl _) (W.expense _ _)

end Blueprint
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Blueprint.decorate
