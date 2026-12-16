import PLParabolaRoom

/-! The polygonal room conditions are produced, not supplied by a drawing.
From arbitrary finitely many ordered terminal abscissae, add the pairwise
midpoints and two walls; the lower sides are precisely adjacent knots. -/
namespace Kuratowski.PLRoomKnots

open PLParabolaRoom RoomSignGeometry ParabolaCut DartSignRun DartInterior
open scoped BigOperators

structure Knots where
  points : Finset ℝ
  left : ℝ
  right : ℝ
  high : ℝ
  left_mem : left∈points
  right_mem : right∈points
  width : left<right
  leftRoof : left^2<high
  rightRoof : right^2<high
  bounds : ∀ t∈points, left≤t ∧ t≤right

def Knots.Adjacent (K : Knots) (a b : ℝ) : Prop :=
  a∈K.points ∧ b∈K.points ∧ a<b ∧ ∀ t∈K.points, t≤a ∨ b≤t

noncomputable def Knots.sides (K : Knots) : Finset Pair := by
  classical
  exact (K.points ×ˢ K.points).filter (fun e => K.Adjacent e.1 e.2)

noncomputable def Knots.floor (K : Knots) : Floor :=
  ⟨K.left,K.right,K.high,K.sides.toList⟩

theorem Knots.mem_lower (K : Knots) {a b : ℝ} :
    (a,b)∈K.floor.lower ↔ K.Adjacent a b := by
  classical
  constructor
  · intro h
    change (a,b)∈K.sides.toList at h
    rw [Finset.mem_toList,Knots.sides,Finset.mem_filter] at h
    exact h.2
  · intro h
    change (a,b)∈K.sides.toList
    rw [Finset.mem_toList,Knots.sides,Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,h⟩

theorem Knots.exists_next (K : Knots) {a b : ℝ}
    (ha : a∈K.points) (hb : b∈K.points) (hab : a<b) :
    ∃ c, K.Adjacent a c ∧ c≤b := by
  classical
  let S := K.points.filter (fun t => a<t)
  have hB : b∈S := Finset.mem_filter.mpr ⟨hb,hab⟩
  let c := S.min' ⟨b,hB⟩
  have HC : c∈S := Finset.min'_mem _ _
  have P := Finset.mem_filter.mp HC
  refine ⟨c,⟨ha,P.1,P.2,?_⟩,Finset.min'_le _ _ hB⟩
  intro t ht
  by_cases H : t≤a
  · exact Or.inl H
  · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht,lt_of_not_ge H⟩))

theorem Knots.exists_prev (K : Knots) {a b : ℝ}
    (ha : a∈K.points) (hb : b∈K.points) (hab : a<b) :
    ∃ c, K.Adjacent c b ∧ a≤c := by
  classical
  let S := K.points.filter (fun t => t<b)
  have hA : a∈S := Finset.mem_filter.mpr ⟨ha,hab⟩
  let c := S.max' ⟨a,hA⟩
  have HC : c∈S := Finset.max'_mem _ _
  have P := Finset.mem_filter.mp HC
  refine ⟨c,⟨P.1,hb,P.2,?_⟩,Finset.le_max' _ _ hA⟩
  intro t ht
  by_cases H : b≤t
  · exact Or.inr H
  · have hT : t∈S := Finset.mem_filter.mpr ⟨ht,lt_of_not_ge H⟩
    exact Or.inl (Finset.le_max' S t hT)

theorem Knots.interval_cover (K : Knots) {x : ℝ} (hx : K.left≤x) (hX : x≤K.right) :
    ∃ a b, K.Adjacent a b ∧ a≤x ∧ x≤b := by
  classical
  by_cases R : x=K.right
  · subst x
    obtain ⟨a,ha,_⟩ := K.exists_prev K.left_mem K.right_mem K.width
    exact ⟨a,K.right,ha,ha.2.2.1.le,le_rfl⟩
  let S := K.points.filter (fun t => t≤x)
  have hL : K.left∈S := Finset.mem_filter.mpr ⟨K.left_mem,hx⟩
  let a := S.max' ⟨K.left,hL⟩
  have hA : a∈S := Finset.max'_mem _ _
  have P := Finset.mem_filter.mp hA
  obtain ⟨b,hB,_⟩ := K.exists_next P.1 K.right_mem (lt_of_le_of_lt P.2 (lt_of_le_of_ne hX R))
  refine ⟨a,b,hB,P.2,?_⟩
  by_contra H
  have bb : b∈S := Finset.mem_filter.mpr ⟨hB.2.1,(lt_of_not_ge H).le⟩
  exact (not_le_of_gt hB.2.2.1) (Finset.le_max' _ _ bb)

theorem Knots.shape (K : Knots) : Shape K.floor := by
  refine ⟨K.width,K.leftRoof,K.rightRoof,?_,?_,?_,?_,?_⟩
  · intro e he
    exact ((K.mem_lower (a:=e.1) (b:=e.2)).mp he).2.2.1
  · obtain ⟨v,hv,_⟩ := K.exists_next K.left_mem K.right_mem K.width
    exact ⟨v,K.mem_lower.mpr hv⟩
  · obtain ⟨u,hu,_⟩ := K.exists_prev K.left_mem K.right_mem K.width
    exact ⟨u,K.mem_lower.mpr hu⟩
  · intro x hx hX
    obtain ⟨a,b,h,hA,hB⟩ := K.interval_cover hx hX
    exact ⟨(a,b),K.mem_lower.mpr h,hA,hB⟩
  · intro e he q hq
    have H := K.mem_lower.mp he
    have Q := K.mem_lower.mp hq
    exact ⟨H.2.2.2 _ Q.1,H.2.2.2 _ Q.2.1⟩

theorem Knots.fit {K : Knots} {c : Chord K.high}
    (hl : c.left∈K.points) (hr : c.right∈K.points)
    (between : ∃ t∈K.points, c.left<t ∧ t<c.right) : Fits K.floor c := by
  obtain ⟨m,hm,hM,hN⟩ := between
  refine ⟨rfl,(K.bounds _ hl).1,(K.bounds _ hr).2,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    exact (K.mem_lower.mp he).2.2.1
  · intro e he
    exact (K.mem_lower.mp he).2.2.2 _ hl
  · intro e he
    exact (K.mem_lower.mp he).2.2.2 _ hr
  · rintro e he rfl
    obtain P|P := (K.mem_lower.mp he).2.2.2 m hm
    · exact (not_le_of_gt hM) P
    · exact (not_le_of_gt hN) P
  · obtain ⟨t,ht,hT⟩ := K.exists_next hl hm hM
    exact ⟨t,ht.2.2.1,lt_of_le_of_lt hT hN,K.mem_lower.mpr ht⟩
  · obtain ⟨t,ht,hT⟩ := K.exists_prev hm hr hN
    exact ⟨t,lt_of_lt_of_le hM hT,ht.2.2.1,K.mem_lower.mpr ht⟩

noncomputable def augmented {n : ℕ} (p : Fin n→ℝ) (L R : ℝ) : Finset ℝ := by
  classical
  exact {L,R} ∪ (Finset.univ.image p) ∪
    (Finset.univ.image (fun i : Fin n×Fin n => (p i.1+p i.2)/2))

theorem augmented_port {n : ℕ} (p : Fin n→ℝ) (L R : ℝ) (i : Fin n) :
    p i∈augmented p L R := by
  classical
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image_of_mem p (Finset.mem_univ _)))))

theorem augmented_midpoint {n : ℕ} (p : Fin n→ℝ) (L R : ℝ) (i j : Fin n) :
    (p i+p j)/2∈augmented p L R := by
  classical
  exact Finset.mem_union.mpr (Or.inr
    (Finset.mem_image_of_mem (fun k : Fin n×Fin n => (p k.1+p k.2)/2)
      (Finset.mem_univ (i,j))))

noncomputable def augmentedKnots {n : ℕ} (p : Fin n→ℝ) (L R H : ℝ)
    (hLR : L<R) (hLH : L^2<H) (hRH : R^2<H)
    (hp : ∀ i, L≤p i ∧ p i≤R) : Knots where
  points := augmented p L R
  left := L
  right := R
  high := H
  left_mem := by classical simp [augmented]
  right_mem := by classical simp [augmented]
  width := hLR
  leftRoof := hLH
  rightRoof := hRH
  bounds := by
    classical
    intro t ht
    simp only [augmented,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at ht
    rcases ht with ((rfl|rfl)|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact ⟨le_rfl,hLR.le⟩
    · exact ⟨hLR.le,le_rfl⟩
    · exact hp i
    · constructor <;> linarith [(hp i.1).1,(hp i.2).1,(hp i.1).2,(hp i.2).2]

theorem augmented_fit {n : ℕ} (p : Fin n→ℝ) (L R H : ℝ)
    (hLR : L<R) (hLH : L^2<H) (hRH : R^2<H)
    (hp : ∀ i, L≤p i ∧ p i≤R)
    {c : Chord H} (i j : Fin n) (hl : c.left=p i) (hr : c.right=p j) :
    Fits (augmentedKnots p L R H hLR hLH hRH hp).floor c := by
  apply Knots.fit
  · rw [hl]; exact augmented_port p L R i
  · rw [hr]; exact augmented_port p L R j
  · refine ⟨(p i+p j)/2,augmented_midpoint p L R i j,?_⟩
    have P := c.proper
    rw [hl,hr] at P ⊢
    exact ⟨by linarith,by linarith⟩


noncomputable def radius {n : ℕ} (p : Fin n→ℝ) : ℝ := 1+∑ i, |p i|

theorem radius_pos {n : ℕ} (p : Fin n→ℝ) : 0<radius p := by
  have P : 0≤∑ i, |p i| := Finset.sum_nonneg fun i _ => abs_nonneg (p i)
  unfold radius
  linarith

theorem radius_bounds {n : ℕ} (p : Fin n→ℝ) (i : Fin n) :
    -radius p<p i ∧ p i<radius p := by
  have P : |p i|≤∑ j, |p j| :=
    Finset.single_le_sum (f:=fun j => |p j|) (fun j _ => abs_nonneg (p j)) (Finset.mem_univ i)
  have L := neg_abs_le (p i)
  have R := le_abs_self (p i)
  unfold radius
  constructor <;> linarith

noncomputable def portKnots {n : ℕ} (p : Fin n→ℝ) : Knots := by
  let m := radius p
  apply augmentedKnots p (-m) m (m^2+1)
  · have H := radius_pos p
    dsimp [m]; linarith
  · ring_nf; linarith
  · linarith
  · exact fun i => ⟨(radius_bounds p i).1.le,(radius_bounds p i).2.le⟩

theorem port_below {n : ℕ} (p : Fin n→ℝ) (i : Fin n) :
    (p i)^2 < (portKnots p).high := by
  change (p i)^2 < (radius p)^2 + 1
  obtain ⟨L,R⟩ := radius_bounds p i
  have P := mul_pos (sub_pos.mpr R) (show 0<radius p + p i by linarith)
  nlinarith

noncomputable def portChord {n : ℕ} (p : Fin n→ℝ) {i j : Fin n}
    (h : p i<p j) : Chord (portKnots p).high :=
  ⟨p i,p j,h,port_below p i,port_below p j⟩

theorem portChord_fit {n : ℕ} (p : Fin n→ℝ) {i j : Fin n} (h : p i<p j) :
    Fits (portKnots p).floor (portChord p h) :=
  augmented_fit p _ _ _ _ _ _ (fun k => ⟨(radius_bounds p k).1.le,(radius_bounds p k).2.le⟩)
    i j rfl rfl

theorem portChord_unchanged {n : ℕ} (p : Fin n→ℝ) {i j : Fin n} (h : p i<p j) (x : Plane) :
    x∈(portKnots p).floor.openRoom ∧ (portChord p h).line.value x=0 ↔
      ∃ t, p i<t ∧ t<p j ∧ x=(t,(p i+p j)*t-(p i)*(p j)) :=
  (portChord_fit p h).line_iff_open_segment x


end Kuratowski.PLRoomKnots

#print axioms Kuratowski.PLRoomKnots.Knots.shape
#print axioms Kuratowski.PLRoomKnots.augmented_fit

#print axioms Kuratowski.PLRoomKnots.portChord_unchanged
