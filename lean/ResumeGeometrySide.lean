import ResumeGeometryRim

/-! The two oriented traversals of each compressed segment occur in
different, explicitly numbered faces. -/
namespace Kuratowski.OnePart.Mode
open Classical CoreBridges Rotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] eqEdge
variable {k : Kind} (M : Mode k)

def ranks : {k : Kind} → (M : Mode k) → M.Segment → ℕ
  | _, .cube, .inl e =>
    let i := e.val.1.val
    let j := e.val.2.val
    i*(9-i)/2+j-i-1
  | _, .cube, .inr (.inl b) => 10 + b.toNat
  | _, .cube, .inr (.inr j) => Fin.elim0 j
  | _, .hex, .inl (a,b) | _, .triangle, .inl (a,b) => a.val*3+b.val
  | _, .hex, .inr (.inl b) | _, .triangle, .inr (.inl b) => 9+b.toNat
  | _, .hex, .inr (.inr j) | _, .triangle, .inr (.inr j) => 11+j.val

def flags : {k : Kind} → Mode k → List ℕ
  | _, .cube => [0,4,3,0,7,3,4,7,1,5,0,1,5,4,2,6,6,5,7,6,2,1,3,2]
  | _, .hex => [5,0,0,3,7,5,6,5,4,6,5,4,1,0,2,4,4,7,1,2,2,3,6,1,3,7]
  | _, .triangle => [3,0,0,5,8,6,1,3,4,1,6,7,5,2,2,4,7,8,1,2,0,1,6,3,7,4,8,5]

def roomId (s : M.Segment) (b : Bool) : ℕ := (M.flags[2*M.ranks s + b.toNat]?).getD 0

def half (s : M.Segment) (b : Bool) : M.Half := (⟨s,Finset.mem_univ _⟩,b)
def markSide (i : k.Edge) : Bool := decide (M.roomId (.inl i) false ≠ M.markFace i)
def here (r : ℕ) := (M.plates[r]?).getD []
def opposite {E : Type} {F : Finset E} (h : Dart F) : Dart F := (h.1,!h.2)

theorem side_in : ∀ s b, M.half s b ∈ M.here (M.roomId s b) := by
  cases M <;> decide +kernel

theorem side_separate : ∀ s b, M.roomId s b ≠ M.roomId s (!b) := by
  cases M <;> decide +kernel

theorem side_mark : ∀ i, M.roomId (.inl i) (M.markSide i) = M.markFace i := by
  cases M <;> decide +kernel

theorem side_idx : ∀ s b, M.roomId s b < M.plates.length := by
  cases M <;> decide +kernel

theorem target_code :
    M.plates.map (List.map (peakCode ∘ dartVertex M.skeleton ∘ opposite)) =
      M.chambers.map (fun x => x.rotate 1) := by
  cases M <;> decide +kernel

theorem peak_inj (k : Kind) : Function.Injective (peakCode (k:=k)) := by
  unfold Function.Injective
  cases k <;> decide +kernel

theorem native_corner {v : k.Vertex} {r : ℕ} (h : vertexCode k v ∈ (M.chambers[r]?).getD []) :
    ∃ d ∈ M.here r, dartVertex M.skeleton (opposite d) = .inl v := by
  have H := congrArg (fun L => (L[r]?).getD []) M.target_code
  simp only [List.getElem?_map] at H
  have hh : peakCode (.inl v) ∈ (M.here r).map (peakCode ∘ dartVertex M.skeleton ∘ opposite) := by
    unfold here
    cases ea : M.plates[r]? <;> cases eb : M.chambers[r]? <;>
      rw [eb] at h <;> simp only [ea,eb,Option.map_none,Option.map_some,Option.getD_some,
        Option.getD_none,List.map_nil] at H ⊢
    · exact h
    · rw [H]; exact List.mem_rotate.mpr h
    · exact (List.not_mem_nil h).elim
    · rw [H]; exact List.mem_rotate.mpr h
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hh
  exact ⟨d,hd,peak_inj k he⟩

end
end Kuratowski.OnePart.Mode
#print axioms Kuratowski.OnePart.Mode.native_corner
#print axioms Kuratowski.OnePart.Mode.side_in
