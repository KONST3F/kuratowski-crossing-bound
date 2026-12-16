import PLRoomBase

/-! Literal new boundary atoms lie in the closed refined chamber. This
seals the sample/contact premises for the next physical insertion. -/
namespace Kuratowski.RoomClosedCarry

open PLRoomBase RoomSimpleRefine RoomMarkerUnique RoomCellCut RoomCellCarry RoomTapeClip RoomTape RoomSignGeometry
open ParabolaCut DartSignRun DartInterior BoundaryEmitter AffineSubdivision DartContactAssembly
open DartContactCount ClipFrontier SignedRoom

variable {D S : Type}

theorem point_in_old_subpiece (g : AffineScalar Plane) (e f : Segment Plane)
    (hf : f∈subdivide g e) {u : ℝ} (hu : 0≤u) (hU : u≤1) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ f.at u=e.at t := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have H := root_inside g e h
    simp only [subdivide,h,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at hf
    obtain (rfl|rfl) := hf
    · have hM := mul_nonneg hu H.1.le
      have hB := mul_le_mul_of_nonneg_right hU H.1.le
      exact ⟨_,hM,by linarith,at_first _ _ _⟩
    · have hM := mul_nonneg hu (sub_nonneg.mpr H.2.1.le)
      have hB := mul_le_mul_of_nonneg_right hU (sub_nonneg.mpr H.2.1.le)
      exact ⟨_,by linarith [H.1],by linarith,at_last _ _ _⟩
  · simp only [subdivide,h,ite_false,List.mem_singleton] at hf
    subst f
    exact ⟨u,hu,hU,rfl⟩

theorem point_in_weak_segment (g : AffineScalar Plane) (e : Segment Plane) (b : Bool)
    (hA : e.start∈weak g b) (hB : e.finish∈weak g b)
    {t : ℝ} (ht : 0≤t) (hT : t≤1) : e.at t∈weak g b := by
  cases b
  · change g.value e.start≤0 at hA
    change g.value e.finish≤0 at hB
    change g.value (e.at t)≤0
    rw [Segment.value_at]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hA)
      (mul_nonpos_of_nonneg_of_nonpos ht hB)
  · change 0≤g.value e.start at hA
    change 0≤g.value e.finish at hB
    change 0≤g.value (e.at t)
    rw [Segment.value_at]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hT) hA) (mul_nonneg ht hB)

theorem weak_of_sign (g : AffineScalar Plane) (x : Plane) (b : Bool)
    (h : sign g x=b) : x∈weak g b := by
  cases b
  · exact le_of_not_gt (by simpa [sign] using h)
  · exact le_of_lt (by simpa [sign] using h)

theorem weak_of_zero (g : AffineScalar Plane) (x : Plane) (b : Bool)
    (h : g.value x=0) : x∈weak g b := by
  cases b
  · exact le_of_eq h
  · exact le_of_eq h.symm

theorem midpoint_weak_all (g : AffineScalar Plane) (e : Segment Plane) (b : Bool)
    (openOff : e.openOff g) (bit : e.midSign g=b) :
    ∀ t : ℝ, 0≤t → t≤1 → e.at t∈weak g b := by
  have E₁ : e.start∈weak g b := by
    by_cases hz : g.value e.start=0
    · exact weak_of_zero g _ b hz
    · exact weak_of_sign g _ b ((e.mid_sign_from_start g openOff hz).symm.trans bit)
  have E₂ : e.finish∈weak g b := by
    by_cases hz : g.value e.finish=0
    · exact weak_of_zero g _ b hz
    · exact weak_of_sign g _ b ((e.mid_sign_from_end g openOff hz).symm.trans bit)
  exact fun _ ht hT => point_in_weak_segment g e b E₁ E₂ ht hT

theorem CutResult.new_boundary_contained {H : ℝ} {p : Chord H} {phys : D→Segment Plane}
    {w : List D} {label : S} {sample : ℝ} (R : CutResult p phys w label sample)
    (C : Set Plane) (hV : Convex ℝ C)
    (onBoundary : ∀ d∈w, ∀ t : ℝ, 0≤t → t≤1 → (phys d).at t∈C)
    (hStrict : ∀ d∈w,leftOf (phys d) (p.point sample))
    {f : (S×Bool)×List (Atom D Plane)}
    (hf : f∈R.edit.newSigned p (Tape.physical R.tape p)) :
    ∀ d∈f.2, ∀ t : ℝ, 0≤t → t≤1 → (Tape.physical R.tape p d).at t∈C ∩ weak p.line f.1.2 := by
  obtain ⟨hA,hB⟩ := included_contacts R.tape p phys w R.rotation
  have ca := mark_in_closed p.line phys w onBoundary hA
  have cb := mark_in_closed p.line phys w onBoundary hB
  have hne := fun d hd => no_overlap_from_sample p (phys d) sample (hStrict d hd)
  intro d hd t ht hT
  have α := R.edit.old_label_retained p (Tape.physical R.tape p) f hf
  by_cases hD : ∃ bit, R.edit.newOriented d bit
  · obtain ⟨b,hb⟩ := hD
    change (d=Atom.reserve R.tape.a (p.point R.tape.left)∧b=true) ∨
      (d=Atom.reserve R.tape.b (p.point R.tape.right)∧b=false) at hb
    rcases hb with (⟨rfl,_⟩|⟨rfl,_⟩)
    · rw [physical_left]
      exact ⟨hV ca cb (sub_nonneg.mpr hT) ht (by ring),
        point_in_weak_segment p.line _ f.1.2 (weak_of_zero _ _ _ (p.point_value _))
          (weak_of_zero _ _ _ (p.point_value _)) ht hT⟩
    · rw [physical_right]
      exact ⟨hV cb ca (sub_nonneg.mpr hT) ht (by ring),
        point_in_weak_segment p.line _ f.1.2 (weak_of_zero _ _ _ (p.point_value _))
          (weak_of_zero _ _ _ (p.point_value _)) ht hT⟩
  have bit : (Tape.physical R.tape p d).midSign p.line=f.1.2 :=
    (R.edit.new_bit_correct p (Tape.physical R.tape p) R.geometry f hf d hd).resolve_left
      (fun h => hD ⟨_,h⟩)
  obtain ⟨d₀,e,rfl,hd₀,hE⟩ :=
    RoomCellCarry.CutResult.ordinary_fragment R (α.2 d hd) (fun b hb => hD ⟨b,hb⟩)
  have hOpen := subdivision_openOff _ _ (hne d₀ hd₀) _ hE
  obtain ⟨u,hu,hU,he⟩ := point_in_old_subpiece p.line (phys d₀) e hE ht hT
  refine ⟨?_,midpoint_weak_all p.line e _ hOpen bit t ht hT⟩
  change e.at t∈C
  exact he.symm ▸ onBoundary d₀ hd₀ u hu hU

end Kuratowski.RoomClosedCarry

#print axioms Kuratowski.RoomClosedCarry.CutResult.new_boundary_contained
