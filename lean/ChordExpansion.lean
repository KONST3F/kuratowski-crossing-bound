
import ChordWitness
import ShortExpand

/-! Lift the four certified chord templates through the old subdivided
branches and prescribed external path, without keeping any unused dummy vertex. -/
namespace Kuratowski.ChordWitness

open Kuratowski
open Classical
noncomputable section

def useful (s : Shape) (x : V) : Prop := s≠Shape.node ∨ x≠7

abbrev TrimV (s : Shape) := {x : V // useful s x}

theorem live_endpoint_useful (s : Shape) : ∀ u v : V,
    live s u v=true → useful s u ∧ useful s v := by
  unfold useful
  cases s <;> decide

theorem used_branch_useful (s : Shape) : ∀ x : U, useful s (branchFun s x) := by
  unfold useful
  cases s <;> decide

theorem used_wire_vertex_useful (s : Shape) :
    ∀ k : K, ∀ i : Fin (len s k+1), useful s (vertexAt s k i) := by
  unfold useful
  cases s <;> decide

/-- Only seven vertices are needed in the destination-node case. -/
def trimmedGraph (s : Shape) : Graph (TrimV s) (E s) :=
  ⟨fun e => (⟨e.val.1,(live_endpoint_useful s _ _ e.property.2).1⟩,
             ⟨e.val.2,(live_endpoint_useful s _ _ e.property.2).2⟩)⟩

def trimmedBranch (s : Shape) : U ↪ TrimV s :=
  ⟨fun x=>⟨branchFun s x,used_branch_useful s x⟩,
    fun _ _ h=>branchFun_injective s (congrArg Subtype.val h)⟩

def trimmedWire (s : Shape) (j : K) :
    (trimmedGraph s).Path (trimmedBranch s (Sum.inl j.1))
      (trimmedBranch s (Sum.inr j.2)) where
  length := (wire s j).length
  positive := (wire s j).positive
  vertex := ⟨fun i=>⟨(wire s j).vertex i,used_wire_vertex_useful s j i⟩,
    fun _ _ h=>(wire s j).vertex.injective (congrArg Subtype.val h)⟩
  edge := (wire s j).edge
  first := Subtype.ext (wire s j).first
  last := Subtype.ext (wire s j).last
  adjacent := fun i=>by
    rcases (wire s j).adjacent i with h|h
    · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
    · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))

theorem trimmed_interior {s : Shape} (j : K) (x : TrimV s) :
    (trimmedWire s j).Interior x ↔ (wire s j).Interior x.val := by
  constructor
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i,hi,hj,congrArg Subtype.val h⟩
  · rintro ⟨i,hi,hj,h⟩
    exact ⟨i,hi,hj,Subtype.ext h⟩

def trimmedWitness (s : Shape) : Subdivision Kind.K33.graph (trimmedGraph s) where
  branch := trimmedBranch s
  wire := trimmedWire s
  interior_avoids_branch := fun j x h=>
    (subdivision s).interior_avoids_branch j x ((trimmed_interior j _).mp h)
  edge_disjoint := (subdivision s).edge_disjoint
  internal_disjoint := fun j k hjk x h hx=>
    (subdivision s).internal_disjoint j k hjk x.val
      ((trimmed_interior j _).mp h) ((trimmed_interior k _).mp hx)

@[simp] theorem trimmedWitness_edges (s : Shape) :
    (trimmedWitness s).edges=(subdivision s).edges := rfl

theorem trimmedWitness_short (s : Shape) :
    ∀ j : K, ((trimmedWitness s).wire j).length≤2 := by cases s <;> decide

universe u v
variable {W : Type u} {F : Type v} {G : Graph W F} {s : Shape}
variable (A : Subdivision (trimmedGraph s) G)

/-- Expand exactly the already proved compressed template using genuine
disjoint paths for the old branch pieces, actual chord and external path. -/
def expandedWitness : Subdivision Kind.K33.graph G :=
  A.composeShort (trimmedWitness s) (trimmedWitness_short s)

theorem expandedWitness_support (e : F) :
    e∈(expandedWitness A).edges ↔ ∃ j∈(subdivision s).edges, e∈(A.wire j).edges := by
  unfold expandedWitness
  rw [A.composeShort_edge_exact (trimmedWitness s) (trimmedWitness_short s),trimmedWitness_edges]

def OutsideOldBranches (e : F) : Prop :=
  ¬∃ j : E s, old s j.val.1 j.val.2 = true ∧ e∈(A.wire j).edges

/-- The expanded witness has no off-core edges other than the two required
paths, and uses each of their edges. In the application the chord path is
the single actual edge and the other path is the whole prescribed thread path. -/
theorem expanded_external_support (e : F) :
    e ∈ (expandedWitness A).edges ∧ OutsideOldBranches A e ↔
      e ∈ (A.wire (exactChord s)).edges ∨ e ∈ (A.wire (exactPath s)).edges := by
  rw [expandedWitness_support A]
  constructor
  · rintro ⟨⟨j,hj,h⟩,ho⟩
    have hz : old s j.val.1 j.val.2 = false := by
      cases h' : old s j.val.1 j.val.2 with
      | false => rfl
      | true => exact (ho ⟨j,h',h⟩).elim
    rcases (exact_external_support s j).mp ⟨hj,hz⟩ with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    rcases h with hc|hp
    · refine ⟨⟨_,exactChord_used s,hc⟩,?_⟩
      rintro ⟨j,hj,hw⟩
      have hne : j≠exactChord s := by
        intro h
        subst j
        rw [chord_is_external s] at hj
        contradiction
      exact Finset.disjoint_left.mp (A.edge_disjoint _ _ hne) hw hc
    · refine ⟨⟨_,exactPath_used s,hp⟩,?_⟩
      rintro ⟨j,hj,hw⟩
      have hne : j≠exactPath s := by
        intro h
        subst j
        rw [path_is_external s] at hj
        contradiction
      exact Finset.disjoint_left.mp (A.edge_disjoint _ _ hne) hw hp

theorem genuine_witness (q p : F)
    (hq : q ∈ (A.wire (exactChord s)).edges) (hp : p ∈ (A.wire (exactPath s)).edges) :
    ∃ S : Finset F, IsKuratowski G S ∧ q∈S ∧ p∈S :=
  ⟨(expandedWitness A).edges,⟨Kind.K33,expandedWitness A,rfl⟩,
   (expanded_external_support A q).mpr (Or.inl hq) |>.1,
   (expanded_external_support A p).mpr (Or.inr hp) |>.1⟩

end
end Kuratowski.ChordWitness
