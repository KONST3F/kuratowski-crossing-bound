import Kuratowski.SewImage
import Kuratowski.SewSquare

/-! A generic affine frame at a vertex. The two components have opposite
signs along every ray leaving the vertex and in particular avoid the closed
southwest quadrant. The parts of the traces not incident to the vertex
form a compact set bounded away from it. -/
namespace Kuratowski.PL.Sew
open Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E} {F : Finset E}

def shear (a : Plane) (c : ℝ) (p : Plane) := (p.1-a.1)+c*(p.2-a.2)
def fan (a : Plane) (c : ℝ) (p : Plane) : Plane :=
  (shear a c p,(p.2-a.2)-2*shear a c p)

theorem fan_center (a : Plane) (c : ℝ) : fan a c a=(0,0) := by simp [fan,shear]

theorem fan_inj (a : Plane) (c : ℝ) : Function.Injective (fan a c) := by
  intro p q eq
  have h₁ : shear a c p = shear a c q := congrArg Prod.fst eq
  have h₂ : (p.2-a.2)-2*shear a c p=(q.2-a.2)-2*shear a c q := congrArg Prod.snd eq
  have hy : p.2=q.2 := by linarith
  unfold shear at h₁
  rw [hy] at h₁
  exact Prod.ext (by linarith) hy

theorem fan_cont (a : Plane) (c : ℝ) : Continuous (fan a c) := by
  have h : Continuous (shear a c) := (continuous_fst.sub continuous_const).add
    ((continuous_snd.sub continuous_const).const_mul c)
  exact h.prodMk ((continuous_snd.sub continuous_const).sub (h.const_mul 2))

theorem fan_affine (a : Plane) (c t : ℝ) (p q : Plane) :
    fan a c (affine t p q) = affine t (fan a c p) (fan a c q) := by
  ext <;> simp only [fan,shear,affine] <;> ring

def margin (p : Plane) := min (min |p.1| |p.2|) (min |p.1+p.2| |p.1-p.2|)
def out (p : Plane) : Prop := p=(0,0) ∨ 0<p.1 ∨ 0<p.2

private theorem fan_ok {a p : Plane} {c : ℝ} (h : |p.2-a.2| < |shear a c p|) :
    out (fan a c p) ∧ 0 < margin (fan a c p) := by
  have h₁ := le_abs_self (p.2-a.2)
  have h₂ := neg_le_abs (p.2-a.2)
  unfold fan out margin
  dsimp only
  rcases lt_abs.mp h with h | h
  · exact ⟨.inr (.inl (by linarith)),lt_min (lt_min (lt_abs.mpr (.inl (by linarith)))
      (lt_abs.mpr (.inr (by linarith)))) (lt_min (lt_abs.mpr (.inr (by linarith)))
      (lt_abs.mpr (.inl (by linarith))))⟩
  · exact ⟨.inr (.inr (by linarith)),lt_min (lt_min (lt_abs.mpr (.inr (by linarith)))
      (lt_abs.mpr (.inl (by linarith)))) (lt_min (lt_abs.mpr (.inl (by linarith)))
      (lt_abs.mpr (.inr (by linarith))))⟩

private theorem choose_shear (a : Plane) (S : Set Plane) (hS : S.Finite) :
    ∃ c : ℝ, ∀ p∈S, p≠a → |p.2-a.2| < |shear a c p| := by
  let f (p : Plane) := |p.1-a.1| / |p.2-a.2|
  obtain ⟨M,hM⟩ := (hS.image f).bddAbove
  let c := max M 0 + 2
  have hc : 0 < c := by unfold c; linarith [le_max_right M (0:ℝ)]
  refine ⟨c,?_⟩
  intro p hp hne
  by_cases hy : p.2=a.2
  · have hx : p.1-a.1≠0 := sub_ne_zero.mpr (fun he => hne (Prod.ext he hy))
    simpa [shear,hy] using abs_pos.mpr hx
  have hyp : 0 < |p.2-a.2| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hd : |p.1-a.1| / |p.2-a.2| < c-1 := by
    have hu : f p ≤ M := hM ⟨p,hp,rfl⟩
    unfold c
    exact lt_of_le_of_lt hu (by linarith [le_max_left M (0:ℝ)])
  have hlarge := (div_lt_iff₀ hyp).mp hd
  have he := abs_add_le (shear a c p) (-(p.1-a.1))
  rw [show shear a c p + -(p.1-a.1)=c*(p.2-a.2) by unfold shear; ring,
    abs_mul,abs_of_pos hc,abs_neg] at he
  linarith

def landmarks (D : Drawing G F) : Set Plane :=
  (⋃ e:F, Set.range (fun i => (D.curves.arc e).point ((D.curves.arc e).knot i))) ∪
    Set.range (fun k => (D.event k).location)

theorem finite_land (D : Drawing G F) : (landmarks D).Finite :=
  (Set.finite_iUnion (fun _ => Set.finite_range _)).union (Set.finite_range _)

theorem frame_choice (D : Drawing G F) (v : V) :
    ∃ c : ℝ,
      (∀ e i, out (fan (D.curves.place v) c
        ((D.curves.arc e).point ((D.curves.arc e).knot i)))) ∧
      (∀ k, 0 < margin (fan (D.curves.place v) c (D.event k).location)) := by
  obtain ⟨c,hc⟩ := choose_shear (D.curves.place v) _ (finite_land D)
  refine ⟨c,?_,fun k => (fan_ok (hc _ (.inr ⟨k,rfl⟩) (event_not_vertex D k v))).2⟩
  intro e i
  by_cases he : (D.curves.arc e).point ((D.curves.arc e).knot i)=D.curves.place v
  · rw [he]; exact .inl (fan_center _ _)
  exact (fan_ok (hc _ (.inl (Set.mem_iUnion.mpr ⟨e,i,rfl⟩)) he)).1

theorem compact_carrier [Finite V] (D : Drawing G F) : IsCompact (carrier D) := by
  have he : carrier D=Set.range D.curves.place ∪ ⋃ e:F, Set.range (D.curves.arc e).point := by
    ext p
    simp only [carrier,Set.mem_ofPred,Set.mem_union,Set.mem_iUnion,Set.mem_range]
  rw [he]
  exact (Set.finite_range _).isCompact.union (isCompact_iUnion fun e =>
    isCompact_range (D.curves.arc e).continuous)

private def offPiece (a : Plane) (A : Arc) (i : Fin A.pieces) : Set Plane :=
  if A.point (A.knot i.castSucc)=a ∨ A.point (A.knot i.succ)=a then ∅
  else A.point '' Set.Icc (A.knot i.castSucc) (A.knot i.succ)

def away (D : Drawing G F) (v : V) : Set Plane :=
  (Set.range D.curves.place \ {D.curves.place v}) ∪
  ⋃ e:F, ⋃ i, offPiece (D.curves.place v) (D.curves.arc e) i

theorem compact_away [Finite V] (D : Drawing G F) (v : V) : IsCompact (away D v) := by
  refine (Set.finite_range _).sdiff.isCompact.union (isCompact_iUnion fun e =>
    isCompact_iUnion fun i => ?_)
  unfold offPiece
  split
  · exact isCompact_empty
  · exact isCompact_Icc.image (D.curves.arc e).continuous

theorem away_ne {D : Drawing G F} {v : V} {p : Plane} (hp : p∈away D v) :
    p≠D.curves.place v := by
  rintro rfl
  rcases hp with h|h
  · exact h.2 rfl
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
  unfold offPiece at hi
  split at hi
  · exact hi
  next hN =>
    obtain ⟨t,⟨hl,hu⟩,ht⟩ := hi
    have H₁ : (D.curves.arc e).knot i.castSucc < t :=
      lt_of_le_of_ne hl (fun he => hN (.inl ((congrArg (D.curves.arc e).point he).trans ht)))
    have H₂ : t < (D.curves.arc e).knot i.succ :=
      lt_of_le_of_ne hu (fun he => hN (.inr ((congrArg (D.curves.arc e).point he.symm).trans ht)))
    exact D.curves.avoid_vertices _ _ ⟨t,
      lt_of_le_of_lt ((D.curves.arc e).knot i.castSucc).property.1 H₁,
      lt_of_lt_of_le H₂ ((D.curves.arc e).knot i.succ).property.2,ht⟩

private theorem scale_out {p : Plane} (hp : out p) {s : ℝ} (hs : 0≤s) :
    out (s*p.1,s*p.2) := by
  rcases hs.eq_or_lt with rfl|hs
  · exact .inl (by simp)
  rcases hp with rfl|h|h
  · exact .inl (by simp)
  · exact .inr (.inl (mul_pos hs h))
  · exact .inr (.inr (mul_pos hs h))

theorem cone_or_away {D : Drawing G F} {v : V} {c : ℝ}
    (hb : ∀ e i, out (fan (D.curves.place v) c
        ((D.curves.arc e).point ((D.curves.arc e).knot i))))
    {p : Plane} (hp : p∈carrier D) : out (fan (D.curves.place v) c p) ∨ p∈away D v := by
  rcases hp with ⟨u,rfl⟩|⟨e,t,rfl⟩
  · by_cases he : D.curves.place u=D.curves.place v
    · rw [he]; exact .inl (.inl (fan_center _ _))
    exact .inr (.inl ⟨⟨u,rfl⟩,he⟩)
  let A := D.curves.arc e
  obtain ⟨i,h₁,h₂⟩ := A.knot_cover t
  by_cases he : A.point (A.knot i.castSucc)=D.curves.place v ∨ A.point (A.knot i.succ)=D.curves.place v
  · left
    obtain ⟨hl,hu⟩ := rate_bounds (A.ordered (Fin.castSucc_lt_succ (i:=i))) h₁ h₂
    change out (fan _ c (A.point t))
    rw [A.segment_affine i t h₁ h₂,fan_affine]
    rcases he with he | he
    · rw [he,fan_center]
      simpa only [rate,affine,mul_zero,zero_add] using scale_out (hb e i.succ) hl
    · rw [he,fan_center]
      simpa only [rate,affine,mul_zero,add_zero] using scale_out (hb e i.castSucc) (sub_nonneg.mpr hu)
  · right
    refine .inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨i,?_⟩⟩)
    rw [offPiece,ite_eq_right he]
    exact ⟨t,⟨h₁,h₂⟩,rfl⟩

theorem sq_cont : Continuous sq := continuous_fst.abs.max continuous_snd.abs

theorem sq_pos {p : Plane} (h : p≠(0,0)) : 0 < sq p := by
  by_cases h₁ : p.1=0
  · have h₂ : p.2≠0 := fun h₂ => h (Prod.ext h₁ h₂)
    exact lt_max_of_lt_right (abs_pos.mpr h₂)
  exact lt_max_of_lt_left (abs_pos.mpr h₁)

theorem frame_distance [Finite V] (D : Drawing G F) (v : V) (c : ℝ) :
    ∃ d : ℝ, 0<d ∧ ∀ p∈away D v, d≤sq (fan (D.curves.place v) c p) := by
  rcases (away D v).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun _ hp => (Set.notMem_empty _ (h ▸ hp)).elim⟩
  obtain ⟨x,hx,hm⟩ := (compact_away D v).exists_isMinOn h
    (sq_cont.comp (fan_cont (D.curves.place v) c)).continuousOn
  exact ⟨_,sq_pos (fun h => away_ne hx
    (fan_inj (D.curves.place v) c (h.trans (fan_center _ _).symm))),isMinOn_iff.mp hm⟩

#print axioms frame_choice
#print axioms cone_or_away
#print axioms frame_distance
end
end Kuratowski.PL.Sew

