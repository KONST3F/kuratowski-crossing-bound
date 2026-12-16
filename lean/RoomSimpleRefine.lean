import RoomMarkerUnique

/-! Ordinary subpieces from the evaluated affine emitter retain disjoint
half-open interiors, even on the two opposite faces of a shared old edge.
On one face they preserve simple adjacency at the uniquely selected
stationary marker. -/
namespace Kuratowski.RoomSimpleRefine

open RoomMarkerUnique RoomCellCut RoomCellCarry RoomTapeClip RoomTape RoomSignGeometry
open ParabolaCut DartSignRun DartInterior BoundaryEmitter AffineSubdivision DartContactAssembly

variable {D : Type}

def halfOpenHas (f : Segment Plane) (x : Plane) : Prop :=
  ∃ u : ℝ, 0≤u ∧ u<1 ∧ x=f.at u

theorem at_injective (e : Segment Plane) (hne : e.start≠e.finish) :
    Function.Injective e.at := by
  intro u v he
  have H := congrArg Prod.fst he
  have K := congrArg Prod.snd he
  simp only [Segment.at,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at H K
  have A : (u-v)*(e.finish.1-e.start.1)=0 := by linarith
  have B : (u-v)*(e.finish.2-e.start.2)=0 := by linarith
  by_contra h
  have ne : u-v≠0 := sub_ne_zero.mpr h
  exact hne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left ne)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp B).resolve_left ne)).symm)

theorem at_first (e : Segment Plane) (k u : ℝ) :
    (takeFirst e k).at u=e.at (u*k) := by
  apply Prod.ext <;> simp only [takeFirst,Segment.at,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem at_last (e : Segment Plane) (k u : ℝ) :
    (takeLast e k).at u=e.at (k+u*(1-k)) := by
  apply Prod.ext <;> simp only [takeLast,Segment.at,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem halfOpen_first {e : Segment Plane} {k x} (hK : 0<k) (hx : halfOpenHas (takeFirst e k) x) :
    ∃ t : ℝ, 0≤t ∧ t<k ∧ x=e.at t := by
  obtain ⟨u,hu,hU,hX⟩ := hx
  exact ⟨u*k,mul_nonneg hu hK.le,by simpa using mul_lt_mul_of_pos_right hU hK,(hX.trans (at_first e k u))⟩

theorem halfOpen_last {e : Segment Plane} {k x} (hk : k<1)
    (hx : halfOpenHas (takeLast e k) x) :
    ∃ t : ℝ, k≤t ∧ t<1 ∧ x=e.at t := by
  obtain ⟨u,hu,hU,hX⟩ := hx
  have H := mul_nonneg hu (sub_nonneg.mpr hk.le)
  have K := mul_lt_mul_of_pos_right hU (sub_pos.mpr hk)
  refine ⟨k+u*(1-k),?_,?_,hX.trans (at_last e k u)⟩
  · linarith
  · linarith

theorem subpiece_halfOpen (g : AffineScalar Plane) (e f : Segment Plane)
    (hf : f∈subdivide g e) {x : Plane} (hx : halfOpenHas f x) : halfOpenHas e x := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have H := root_inside g e h
    simp only [subdivide,h,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at hf
    obtain (rfl|rfl) := hf
    · obtain ⟨t,ht,hu,hX⟩ := halfOpen_first H.1 hx
      exact ⟨t,ht,lt_trans hu H.2.1,hX⟩
    · obtain ⟨t,ht,hu,hX⟩ := halfOpen_last H.2.1 hx
      exact ⟨t,le_trans H.1.le ht,hu,hX⟩
  · simp only [subdivide,h,ite_false,List.mem_singleton] at hf
    exact hf ▸ hx

theorem subpiece_disjoint (g : AffineScalar Plane) (e f₀ f₁ : Segment Plane)
    (hE : e.start≠e.finish) (h0 : f₀∈subdivide g e) (h1 : f₁∈subdivide g e)
    (differ : f₀≠f₁) {x : Plane} (hA : halfOpenHas f₀ x) (hB : halfOpenHas f₁ x) : False := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · have H := root_inside g e h
    simp only [subdivide,h,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at h0 h1
    obtain (rfl|rfl) := h0 <;> obtain (rfl|rfl) := h1
    · exact differ rfl
    · obtain ⟨u,_,hU,U⟩ := halfOpen_first H.1 hA
      obtain ⟨v,hV,_,V⟩ := halfOpen_last H.2.1 hB
      exact (not_lt_of_ge hV) ((at_injective e hE (U.symm.trans V)) ▸ hU)
    · obtain ⟨u,_,hU,U⟩ := halfOpen_first H.1 hB
      obtain ⟨v,hV,_,V⟩ := halfOpen_last H.2.1 hA
      exact (not_lt_of_ge hV) ((at_injective e hE (U.symm.trans V)) ▸ hU)
    · exact differ rfl
  · simp only [subdivide,h,ite_false,List.mem_singleton] at h0 h1
    exact differ (h0.trans h1.symm)

theorem ordinary_halfOpen_unique (g : AffineScalar Plane) (phys : D→Segment Plane)
    (w : List D) (simple : SimpleSideWord phys w)
    (nondegenerate : ∀ d∈w,(phys d).start≠(phys d).finish)
    {d d' : D} {a b : Segment Plane}
    (ha : Atom.edge d a∈emitBoundary g phys w)
    (hb : Atom.edge d' b∈emitBoundary g phys w) {x : Plane}
    (hx : halfOpenHas a x) (hy : halfOpenHas b x) :
    d=d' ∧ a=b := by
  obtain ⟨hd,hA⟩ := (emits_fragment_exact g phys w d a).mp ha
  obtain ⟨hd',hB⟩ := (emits_fragment_exact g phys w d' b).mp hb
  have E : d=d' := by
    by_contra h
    obtain ⟨u,hu,hU,U⟩ := subpiece_halfOpen g _ _ hA hx
    obtain ⟨v,hv,hV,V⟩ := subpiece_halfOpen g _ _ hB hy
    exact simple.halfOpenDisjoint d hd d' hd' h u v hu hU hv hV (U.symm.trans V)
  subst d'
  refine ⟨rfl,?_⟩
  by_contra h
  exact subpiece_disjoint g _ _ _ (nondegenerate d hd) hA hB h hx hy

def Atom.origin (a : Atom D Plane) : D :=
  match a with
  | .edge d _ => d
  | .reserve d _ => d

theorem emit_origin (g : AffineScalar Plane) (d : D) (e : Segment Plane)
    {a : Atom D Plane} (ha : a∈emit g d e) : Atom.origin a=d := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · simp only [emit,h,ite_true,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with (rfl|rfl|rfl) <;> rfl
  · rw [emit,ite_eq_right h] at ha
    by_cases hz : g.value e.start=0
    · rw [ite_eq_left hz] at ha
      rcases List.mem_cons.mp ha with (rfl|ha)
      · rfl
      · obtain rfl := List.mem_singleton.mp ha; rfl
    · rw [ite_eq_right hz] at ha
      obtain rfl := List.mem_singleton.mp ha; rfl

theorem emit_nodup (g : AffineScalar Plane) (d : D) (e : Segment Plane)
    (hE : e.start≠e.finish) : (emit g d e).Nodup := by
  by_cases h : opposite (g.value e.start) (g.value e.finish)
  · rw [emit,ite_eq_left h]
    have H := root_inside g e h
    have ne : takeFirst e (root g e)≠takeLast e (root g e) := by
      intro E
      have EA := congrArg Segment.start E
      change e.start=e.at (root g e) at EA
      have EE : e.at 0=e.at (root g e) := by simpa [Segment.at] using EA
      exact H.1.ne (at_injective e hE EE)
    simp [ne]
  · rw [emit,ite_eq_right h]
    by_cases hz : g.value e.start=0 <;> simp [hz]

theorem emit_boundary_nodup (g : AffineScalar Plane) (phys : D→Segment Plane) (w : List D)
    (hN : w.Nodup) (hE : ∀ d∈w,(phys d).start≠(phys d).finish) :
    (emitBoundary g phys w).Nodup := by
  induction w with
  | nil => simp [emitBoundary]
  | cons d ds ih =>
    rw [emitBoundary,List.flatMap_cons]
    have hW := List.nodup_cons.mp hN
    have hTail : (emitBoundary g phys ds).Nodup :=
      ih hW.2 (fun d hd => hE d (List.mem_cons_of_mem _ hd))
    refine List.nodup_append.mpr ⟨emit_nodup g d (phys d) (hE d List.mem_cons_self),hTail,?_⟩
    intro a ha a' hB he
    subst a'
    obtain ⟨d',hd',hB⟩ := List.mem_flatMap.mp hB
    have E := (emit_origin g d (phys d) ha).symm.trans (emit_origin g d' (phys d') hB)
    exact hW.1 (E.symm ▸ hd')

end Kuratowski.RoomSimpleRefine

#print axioms Kuratowski.RoomSimpleRefine.ordinary_halfOpen_unique
#print axioms Kuratowski.RoomSimpleRefine.emit_boundary_nodup
