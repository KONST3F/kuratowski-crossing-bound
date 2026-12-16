import PLRoomBoundary

/-! Literal chord events in a PL room, and reversal compatibility of the
actual affine subdivision of any shared old edge. -/
namespace Kuratowski.PLRoomEvents

open PLRoomBoundary PLRoomKnots PLParabolaRoom RoomCut RoomSignGeometry
open ParabolaCut DartSignRun AffineSubdivision

noncomputable def polygonGeometry {I : Type} {H : ℝ} (f : Floor)
    (c : Chord H) (h : Fits f c) (old : I→Chord H)
    (hPort : ∀ i, c.left≠(old i).left ∧ c.left≠(old i).right) : Geometry Plane I :=
  { c.geometry old hPort with
    room := f.openRoom
    roomOpen := f.openRoom_open
    roomConvex := f.openRoom_convex
    through := by
      intro t ht hT
      change (0,-c.left*c.right)+t • (1,c.left+c.right)∈f.openRoom ∧
        c.line.value ((0,-c.left*c.right)+t • (1,c.left+c.right))=0
      rw [← c.point_mixture]
      exact ⟨h.openChord_point ht hT,c.point_value t⟩
    fullChord := by
      intro x hx hz
      obtain ⟨t,ht,hT,hx⟩ := (h.line_iff_open_segment x).mp ⟨hx,hz⟩
      exact ⟨t,ht,hT,hx.trans (c.point_mixture t)⟩ }

theorem polygon_events {n m : ℕ} {p : Fin n→ℝ} (hP : StrictMono p)
    (hTriple : GenericRoom.NoTriple p) (e : GenericRoom.Chord n)
    (old : Fin m→GenericRoom.Chord n) (hinj : Function.Injective old)
    (hPorts : ∀ i, e.1.1≠(old i).1.1 ∧ e.1.1≠(old i).1.2) :
    let K := portKnots p
    let a := ofGeneric hP K.high (port_below p) e
    let b := fun i => ofGeneric hP K.high (port_below p) (old i)
    let d := polygonGeometry (orderedFloor K) a
      (ordered_fit K (portChord_fit p (hP e.2))) b
      (fun i => ⟨fun h => (hPorts i).1 (hP.injective h),
        fun h => (hPorts i).2 (hP.injective h)⟩)
    ∃ events : List (Fin m), events.Nodup ∧ (∀ i, i∈events ↔ d.event i) ∧
      events.Pairwise (fun i j => d.root i<d.root j) :=
  generic_cut_geometry hP hTriple _ (port_below p) e old hinj hPorts

section Reverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rev (e : Segment E) : Segment E := ⟨e.finish,e.start⟩

theorem rev_at (e : Segment E) (t : ℝ) : (rev e).at t=e.at (1-t) := by
  simp only [rev,Segment.at,sub_sub_cancel]
  exact add_comm _ _

theorem opposite_rev (g : AffineScalar E) (e : Segment E) :
    opposite (g.value (rev e).start) (g.value (rev e).finish) ↔
      opposite (g.value e.start) (g.value e.finish) := by
  simp only [rev,opposite]
  tauto

theorem root_rev (g : AffineScalar E) (e : Segment E)
    (h : opposite (g.value e.start) (g.value e.finish)) :
    root g (rev e)=1-root g e := by
  symm
  apply AffineSubdivision.root_eq
  · rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> change g.value e.start≠g.value e.finish <;> linarith
  · rw [rev_at,sub_sub_cancel]
    exact (root_inside g e h).2.2

theorem shared_root_point (g : AffineScalar E) (e : Segment E)
    (h : opposite (g.value e.start) (g.value e.finish)) :
    (rev e).at (root g (rev e))=e.at (root g e) := by
  rw [root_rev g e h,rev_at,sub_sub_cancel]

theorem shared_segments (g : AffineScalar E) (e : Segment E) :
    subdivide g (rev e)=(subdivide g e).reverse.map rev := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have H := (opposite_rev g e).mpr h
    simp only [subdivide,h,H,ite_true,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.map_cons,List.map_nil]
    have K := shared_root_point g e h
    change (⟨e.finish, (rev e).at (root g (rev e))⟩ : Segment E) ::
      [⟨(rev e).at (root g (rev e)),e.start⟩] =
      ⟨e.finish,e.at (root g e)⟩::[⟨e.at (root g e),e.start⟩]
    rw [K]
  · have H : ¬opposite (g.value (rev e).start) (g.value (rev e).finish) :=
      fun x => h ((opposite_rev g e).mp x)
    simp [subdivide,h,H]

end Reverse
end Kuratowski.PLRoomEvents

#print axioms Kuratowski.PLRoomEvents.polygon_events
#print axioms Kuratowski.PLRoomEvents.shared_segments
