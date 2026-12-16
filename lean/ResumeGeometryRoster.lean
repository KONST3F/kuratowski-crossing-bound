import ResumeGeometryGraph
import ResumeGeometryDrawing

/-! A simple list partition of the pre-existing vertices is enough.
All additional four-cycles are appended to the list of crossings. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical PlanarizationSeed
noncomputable section

variable {α R K Z V E : Type} [DecidableEq α]

structure Roster (vs : FaceBook α) (V : Type) where
  nodes : List V
  complete : ∀ v, v ∈ nodes
  mouth : V → List α
  bends : FaceBook α
  joints : FaceBook α
  census : vs.Perm (nodes.map mouth ++ bends ++ joints)

namespace Roster
variable {vs : FaceBook α} (A : Roster vs V)

abbrev Label := Ordinary V (Fin A.bends.length) ⊕ Fin A.joints.length

def word : A.Label → List α
  | .inl (.inl v) => A.mouth v
  | .inl (.inr i) => A.bends.get i
  | .inr i => A.joints.get i

def namesList : List A.Label :=
  A.nodes.map (fun v => .inl (.inl v)) ++ List.ofFn (fun b => .inl (.inr b)) ++
    List.ofFn (fun k => .inr k)

omit [DecidableEq α] in
theorem shows (x : A.Label) : x ∈ A.namesList := by
  rcases x with (v|b)|k
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,A.complete _,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨b,rfl⟩))
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨k,rfl⟩)

omit [DecidableEq α] in
theorem printed : vs.Perm (A.namesList.map A.word) := by
  rw [namesList,List.map_append,List.map_append,List.map_map,List.map_ofFn,List.map_ofFn]
  change vs.Perm (A.nodes.map A.mouth ++ List.ofFn A.bends.get ++ List.ofFn A.joints.get)
  rw [List.ofFn_get,List.ofFn_get]
  exact A.census

def names (h : vs.Nodup) : Names vs A.Label where
  word := A.word
  mem v := A.printed.mem_iff.mpr (List.mem_map.mpr ⟨_,A.shows v,rfl⟩)
  unique _ _ he := List.inj_on_of_nodup_map (A.printed.nodup h) (A.shows _) (A.shows _) he
  cover u hu := by
    obtain ⟨v,_,h⟩ := List.mem_map.mp (A.printed.mem_iff.mp hu)
    exact ⟨v,h⟩

end Roster

def Alternating {E : Type} (F : Finset E) (φ : α → Option F) (u : List α) : Prop :=
  ∃ a b, u.map φ = [a,b,a,b] ∧ ∀ e : F, a = some e → b ≠ some e

structure Inscription (G : Graph V E) (F : Finset E) {vs : FaceBook α}
    (φ : α → Option F) (A : Roster vs V) : Prop where
  mouth : ∀ (v : V) (e : F), TaggedVertices.hits F φ e (A.mouth v) =
    (if (G.ends e.val).1 = v then 1 else 0) + (if (G.ends e.val).2 = v then 1 else 0)
  bend : ∀ u ∈ A.bends, ∃ f, u.map φ = [f,f]
  joints : ∀ u ∈ A.joints, Alternating F φ u

namespace Blueprint
variable {G : Graph V E} {F : Finset E} {W : Rooms α R K (Option F)} (P : Blueprint W)
variable (A : Roster P.vertices V)

def supplement : Roster P.vs V where
  nodes := A.nodes
  complete := A.complete
  mouth v := (A.mouth v).map W.old
  bends := A.bends.map (List.map W.old)
  joints := A.joints.map (List.map W.old) ++ W.inside P.rows
  census := by
    have H := (A.census.map (List.map W.old)).append_right (W.inside P.rows)
    simpa only [vs,Rooms.finalV,List.map_append,List.map_map,Function.comp_def,List.append_assoc] using H

def Different : Prop :=
  ∀ r ∈ P.rows, ∀ i j, (W.room r).alternates i j → ∀ e : F,
    W.shade r i = some e → W.shade r j ≠ some e

theorem extended (H : Inscription G F W.colour A) (diff : P.Different) :
    Inscription G F W.dye (P.supplement A) where
  mouth v e := by
    change TaggedVertices.hits F W.dye e ((A.mouth v).map W.old) = _
    rw [TaggedVertices.hits,List.map_map]
    exact H.mouth _ _
  bend u hu := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [List.map_map]
    exact H.bend _ hv
  joints u hu := by
    rcases List.mem_append.mp hu with hm|hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      unfold Alternating
      rw [List.map_map]
      exact H.joints _ hv
    · obtain ⟨r,hr,i,j,h,rfl⟩ := W.inner_record hm
      exact ⟨W.shade r i,W.shade r j,(W.stock r).tile_tint i j,diff r hr i j h⟩

end Blueprint
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Blueprint.extended
