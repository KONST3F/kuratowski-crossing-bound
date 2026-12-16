import RoomSimpleCarry

/-! The initial literal polygonal chamber has a simple half-open boundary
with exact CCW cyclic word and geometric frontier. In particular the
noncoincident marker property is available at the first chord insertion. -/
namespace Kuratowski.PLRoomBase

open RoomSimpleCarry RoomSimpleRefine RoomMarkerUnique PLRoomBoundary PLRoomKnots PLParabolaRoom
open RoomSignGeometry ParabolaCut DartSignRun DartInterior

theorem knot_below (K : Knots) {x : ℝ} (hx : x∈K.points) : x^2<K.high := by
  obtain ⟨hl,hr⟩ := K.bounds x hx
  by_cases h : 0≤x
  · have H := mul_nonneg (sub_nonneg.mpr hr) (add_nonneg (le_trans h hr) h)
    have E : x^2≤K.right^2 := by nlinarith
    exact lt_of_le_of_lt E K.rightRoof
  · have Z : 0≤ -x-K.left := by linarith
    have H := mul_nonneg (sub_nonneg.mpr hl) Z
    have E : x^2≤K.left^2 := by nlinarith
    exact lt_of_le_of_lt E K.leftRoof

theorem start_steps {A : Type*} (x : A) (xs : List A) :
    (stepsFrom x xs).map Prod.fst ++ [lastFrom x xs] = x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [stepsFrom,List.map_cons,List.cons_append,lastFrom,ih]

theorem boundary_starts (K : Knots) :
    (orderedFloor K).boundary.map Segment.start =
      (orderedKnots K).map parabola ++ [(K.right,K.high),(K.left,K.high)] := by
  obtain ⟨ys,he,hLast⟩ := ordered_ends K
  change (((steps (orderedKnots K)).map lowerEdge)++
    [(orderedFloor K).rightSide,(orderedFloor K).roof,(orderedFloor K).leftSide]).map Segment.start=_
  rw [he,List.map_append,List.map_map]
  have F : (Segment.start ∘ lowerEdge) = (parabola ∘ Prod.fst) := rfl
  rw [F,← List.map_map]
  have J := congrArg (List.map parabola) (start_steps K.left ys)
  rw [hLast,List.map_append] at J
  change (List.map parabola (List.map Prod.fst (stepsFrom K.left ys)))++
    [(K.right,K.right^2),(K.right,K.high),(K.left,K.high)] =
    List.map parabola (K.left::ys)++[(K.right,K.high),(K.left,K.high)]
  rw [← J]
  simp [parabola,List.append_assoc]

theorem boundary_nodup (K : Knots) : (orderedFloor K).boundary.Nodup := by
  apply List.Nodup.of_map (f:=Segment.start)
  rw [boundary_starts]
  refine List.nodup_append.mpr ⟨(Finset.sort_nodup _ _).map ?_,?_,?_⟩
  · intro a b h
    exact congrArg Prod.fst h
  · simp [ne_of_gt K.width]
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have H := knot_below K ((ordered_mem K _).mp ha)
    rcases List.mem_cons.mp hy with (rfl|hy)
    · exact (ne_of_lt H) (congrArg Prod.snd he)
    · obtain rfl := List.mem_singleton.mp hy
      exact (ne_of_lt H) (congrArg Prod.snd he)

theorem lerp_lt {a b t : ℝ} (hab : a<b) (ht : 0≤t) (hT : t<1) :
    a≤(1-t)*a+t*b ∧ (1-t)*a+t*b<b := by
  have H := mul_nonneg ht (sub_nonneg.mpr hab.le)
  have P := mul_pos (sub_pos.mpr hT) (sub_pos.mpr hab)
  constructor <;> linarith

theorem lerp_down {a b t : ℝ} (hab : a<b) (ht : 0≤t) (hT : t<1) :
    a<(1-t)*b+t*a ∧ (1-t)*b+t*a≤b := by
  have H := mul_nonneg ht (sub_nonneg.mpr hab.le)
  have P := mul_pos (sub_pos.mpr hT) (sub_pos.mpr hab)
  constructor <;> linarith

theorem lower_properties (K : Knots) (e : Pair) (he : K.Adjacent e.1 e.2)
    {x : Plane} (hx : halfOpenHas (lowerEdge e) x) :
    e.1≤x.1 ∧ x.1<e.2 ∧ K.left≤x.1 ∧ x.1<K.right ∧ x.2<K.high ∧
      (x.1=K.left → x.2=K.left^2) := by
  obtain ⟨t,ht,hT,rfl⟩ := hx
  have H := lerp_lt he.2.2.1 ht hT
  have L := K.bounds e.1 he.1
  have R := K.bounds e.2 he.2.1
  have U₁ := knot_below K he.1
  have U₂ := knot_below K he.2.1
  have U₀ : (1-t)*K.high+t*K.high=K.high := by ring
  have U := weighted_lt (1-t) t _ _ _ _ (sub_nonneg.mpr hT.le) ht (by ring) U₁ U₂
  rw [U₀] at U
  refine ⟨H.1,H.2,le_trans L.1 H.1,lt_of_lt_of_le H.2 R.2,U,?_⟩
  intro h
  have E : e.1=K.left := le_antisymm (h ▸ H.1) L.1
  have hP : (1-t)*e.1+t*e.2=K.left := h
  have hZ : t=0 := by
    by_contra ht0
    have pos := mul_pos (lt_of_le_of_ne ht (fun h => ht0 h.symm)) (sub_pos.mpr he.2.2.1)
    linarith
  simp [lowerEdge,Segment.at,hZ,E]

theorem right_properties (K : Knots) {x : Plane}
    (hx : halfOpenHas (orderedFloor K).rightSide x) :
    x.1=K.right ∧ K.right^2≤x.2 ∧ x.2<K.high := by
  obtain ⟨t,ht,hT,rfl⟩ := hx
  refine ⟨?_,lerp_lt K.rightRoof ht hT⟩
  simp only [Floor.rightSide,Segment.at,orderedFloor,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

theorem roof_properties (K : Knots) {x : Plane}
    (hx : halfOpenHas (orderedFloor K).roof x) :
    K.left<x.1 ∧ x.1≤K.right ∧ x.2=K.high := by
  obtain ⟨t,ht,hT,rfl⟩ := hx
  have H := lerp_down K.width ht hT
  refine ⟨H.1,H.2,?_⟩
  simp only [Floor.roof,Segment.at,orderedFloor,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  ring

theorem left_properties (K : Knots) {x : Plane}
    (hx : halfOpenHas (orderedFloor K).leftSide x) :
    x.1=K.left ∧ K.left^2<x.2 ∧ x.2≤K.high := by
  obtain ⟨t,ht,hT,rfl⟩ := hx
  refine ⟨?_,lerp_down K.leftRoof ht hT⟩
  simp only [Floor.leftSide,Segment.at,orderedFloor,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

theorem adjacent_nonoverlap (K : Knots) (e f : Pair)
    (he : K.Adjacent e.1 e.2) (hf : K.Adjacent f.1 f.2) (hne : e≠f)
    {x : ℝ} (hE : e.1≤x ∧ x<e.2) (hF : f.1≤x ∧ x<f.2) : False := by
  have eq : e.1=f.1 := by
    rcases lt_trichotomy e.1 f.1 with h|h|h
    · have h' := (he.2.2.2 _ hf.1).resolve_left (not_le_of_gt h)
      linarith [hE.2,hF.1]
    · exact h
    · have h' := (hf.2.2.2 _ he.1).resolve_left (not_le_of_gt h)
      linarith [hF.2,hE.1]
  have eq' : e.2=f.2 := le_antisymm
    ((he.2.2.2 _ hf.2.1).resolve_left (by linarith [hf.2.2.1]))
    ((hf.2.2.2 _ he.2.1).resolve_left (by linarith [he.2.2.1]))
  exact hne (Prod.ext eq eq')

theorem boundary_case (K : Knots) {d : Segment Plane} (hd : d∈(orderedFloor K).boundary) :
    (∃ e, K.Adjacent e.1 e.2 ∧ d=lowerEdge e) ∨
      d=(orderedFloor K).rightSide ∨ d=(orderedFloor K).roof ∨
      d=(orderedFloor K).leftSide := by
  rcases List.mem_append.mp hd with (h|h)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨e,K.mem_lower.mp ((mem_ordered_floor K e).mp he),rfl⟩
  · exact Or.inr (by simpa using h)

theorem boundary_halfOpen (K : Knots) :
    SimpleSideWord id (orderedFloor K).boundary := by
  refine ⟨boundary_nodup K,?_⟩
  intro d hd e he ne t u ht hT hu hU h
  let x := d.at t
  have A : halfOpenHas d x := ⟨t,ht,hT,rfl⟩
  have B : halfOpenHas e x := ⟨u,hu,hU,h⟩
  have cases₁ := boundary_case K hd
  have cases₂ := boundary_case K he
  rcases cases₁ with (⟨d,hD,rfl⟩|rfl|rfl|rfl) <;>
    rcases cases₂ with (⟨e,hE,rfl⟩|rfl|rfl|rfl)
  · exact adjacent_nonoverlap K d e hD hE (fun eq => ne (congrArg lowerEdge eq))
      ⟨(lower_properties K d hD A).1,(lower_properties K d hD A).2.1⟩
      ⟨(lower_properties K e hE B).1,(lower_properties K e hE B).2.1⟩
  · have D := lower_properties K _ hD A
    have E := right_properties K B
    linarith [D.2.2.2.1,E.1]
  · have D := lower_properties K _ hD A
    have E := roof_properties K B
    linarith [D.2.2.2.2.1,E.2.2]
  · have D := lower_properties K _ hD A
    have E := left_properties K B
    linarith [D.2.2.2.2.2 E.1,E.2.1]
  · have E := lower_properties K _ hE B
    have D := right_properties K A
    linarith [E.2.2.2.1,D.1]
  · exact ne rfl
  · have D := right_properties K A
    have E := roof_properties K B
    linarith [D.2.2,E.2.2]
  · have D := right_properties K A
    have E := left_properties K B
    linarith [K.width,D.1,E.1]
  · have D := roof_properties K A
    have E := lower_properties K _ hE B
    linarith [E.2.2.2.2.1,D.2.2]
  · have D := roof_properties K A
    have E := right_properties K B
    linarith [D.2.2,E.2.2]
  · exact ne rfl
  · have D := roof_properties K A
    have E := left_properties K B
    linarith [D.1,E.1]
  · have D := left_properties K A
    have E := lower_properties K _ hE B
    linarith [E.2.2.2.2.2 D.1,D.2.1]
  · have D := left_properties K A
    have E := right_properties K B
    linarith [K.width,D.1,E.1]
  · have D := left_properties K A
    have E := roof_properties K B
    linarith [D.1,E.1]
  · exact ne rfl


theorem closedRoom_convex (f : Floor) : Convex ℝ f.closedRoom := by
  intro x hx y hy a b ha hb hab
  have K (s : ℝ) : a*s+b*s=s := by calc
    _ = (a+b)*s := by ring
    _ = _ := by rw [hab,one_mul]
  have L := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  have R := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  have T := add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
  rw [K] at L R T
  refine ⟨L,R,T,?_⟩
  intro e he
  have H := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 e he) ha)
    (mul_le_mul_of_nonneg_left (hy.2.2.2 e he) hb)
  have J : sec e (a • x+b • y).1=a*sec e x.1+b*sec e y.1 := by
    simp only [sec,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    rw [show (b:ℝ)=1-a by linarith]
    ring
  exact J.symm ▸ H

theorem knot_under_roof (K : Knots) {x z : ℝ} (hx : x∈K.points)
    (hz : x^2≤z) (hZ : z≤K.high) : (x,z)∈(orderedFloor K).closedRoom := by
  refine ⟨(K.bounds x hx).1,(K.bounds x hx).2,hZ,?_⟩
  intro e he
  have H := K.mem_lower.mp ((mem_ordered_floor K e).mp he)
  exact le_trans (below_knot e H.2.2.1 x (H.2.2.2 _ hx)) hz

theorem boundary_endpoints (K : Knots) {d : Segment Plane} (hd : d∈(orderedFloor K).boundary) :
    d.start∈(orderedFloor K).closedRoom ∧ d.finish∈(orderedFloor K).closedRoom := by
  rcases boundary_case K hd with (⟨e,he,rfl⟩|rfl|rfl|rfl)
  · exact ⟨knot_under_roof K he.1 le_rfl (knot_below K he.1).le,
      knot_under_roof K he.2.1 le_rfl (knot_below K he.2.1).le⟩
  · exact ⟨knot_under_roof K K.right_mem le_rfl K.rightRoof.le,
      knot_under_roof K K.right_mem K.rightRoof.le le_rfl⟩
  · exact ⟨knot_under_roof K K.right_mem K.rightRoof.le le_rfl,
      knot_under_roof K K.left_mem K.leftRoof.le le_rfl⟩
  · exact ⟨knot_under_roof K K.left_mem K.leftRoof.le le_rfl,
      knot_under_roof K K.left_mem le_rfl K.leftRoof.le⟩

theorem boundary_contained (K : Knots) {d : Segment Plane} (hd : d∈(orderedFloor K).boundary)
    (t : ℝ) (ht : 0≤t) (hT : t≤1) : d.at t ∈(orderedFloor K).closedRoom := by
  obtain ⟨hA,hB⟩ := boundary_endpoints K hd
  exact (closedRoom_convex _) hA hB (sub_nonneg.mpr hT) ht (by ring)

theorem boundary_nondegenerate (K : Knots) {d : Segment Plane} (hd : d∈(orderedFloor K).boundary) :
    d.start≠d.finish := by
  rcases boundary_case K hd with (⟨e,he,rfl⟩|rfl|rfl|rfl) <;> intro H
  · exact he.2.2.1.ne (congrArg Prod.fst H)
  · exact K.rightRoof.ne (congrArg Prod.snd H)
  · exact K.width.ne (congrArg Prod.fst H).symm
  · exact K.leftRoof.ne (congrArg Prod.snd H).symm

end Kuratowski.PLRoomBase

#print axioms Kuratowski.PLRoomBase.boundary_halfOpen

#print axioms Kuratowski.PLRoomBase.boundary_contained
