import Kuratowski.SharpCopies
import Kuratowski.BaseK5Drawing
import PLTranslate

/-! A constructive upper witness for every example, independent of the
general upper bound. Translate the one-crossing drawing of K5 into k
disjoint vertical strips, preserving the actual labelled crossing events. -/
namespace Kuratowski.PL.Sharp
open Classical
noncomputable section

abbrev Single := Drawing Kind.K5.graph (Finset.univ : Finset Kind.K5.Edge)
abbrev LocalEdge := ↥(Finset.univ : Finset Kind.K5.Edge)
abbrev GlobalEdge (k : ℕ) := ↥(Finset.univ : Finset (Edge k))

def InPicture (D : Single) (p : Plane) : Prop :=
  (∃ v, D.curves.place v = p) ∨ ∃ e t, (D.curves.arc e).point t = p

theorem crossing_in_picture (D : Single) (t : Fin D.crossings) :
    InPicture D (D.event t).location := by
  obtain ⟨_,_,⟨u,_,_,hu⟩,_⟩ := (D.event t).proper
  exact Or.inr ⟨_,u,hu⟩

structure Stack (k : ℕ) where
  localDrawing : Fin k → Single
  count : ∀ i, (localDrawing i).crossings = 1
  separate : ∀ i j p, InPicture (localDrawing i) p → InPicture (localDrawing j) p → i = j

theorem exists_stack (k : ℕ) : Nonempty (Stack k) := by
  let D : Single := BaseK5.drawing
  obtain ⟨a,b,hv,he⟩ := D.x_bounds
  have hab : a ≤ b := (hv (0:Fin 5)).1.trans (hv (0:Fin 5)).2
  let δ := b-a+1
  let offset (i : Fin k) : ℝ := (i.val:ℝ) * δ
  have interval (i : Fin k) (p : Plane) (h : InPicture (D.shiftX (offset i)) p) :
      a + offset i ≤ p.1 ∧ p.1 ≤ b + offset i := by
    rcases h with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · rw [Drawing.shiftX_vertex_x]
      exact ⟨add_le_add_left (hv v).1 _,add_le_add_left (hv v).2 _⟩
    · rw [Drawing.shiftX_arc_x]
      exact ⟨add_le_add_left (he e t).1 _,add_le_add_left (he e t).2 _⟩
  have gap (i j : Fin k) (h : i < j) : b + offset i < a + offset j := by
    have hh : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ δ by unfold δ; linarith)
    unfold offset
    unfold δ at *
    linarith
  refine ⟨⟨fun i => D.shiftX (offset i),fun _ => rfl,?_⟩⟩
  intro i j p hi hj
  obtain ⟨hi₀,hi₁⟩ := interval i p hi
  obtain ⟨hj₀,hj₁⟩ := interval j p hj
  exact le_antisymm (le_of_not_gt (fun h => (gap _ _ h).not_ge (hi₀.trans hj₁)))
    (le_of_not_gt (fun h => (gap _ _ h).not_ge (hj₀.trans hi₁)))

variable {k : ℕ} (L : Stack k)

def liftEdge (i : Fin k) (e : LocalEdge) : GlobalEdge k := ⟨(i,e.val),Finset.mem_univ _⟩

theorem lift_edge_inj (i : Fin k) : Function.Injective (liftEdge i) := by
  intro a b e
  exact Subtype.ext (congrArg (fun x : GlobalEdge k => x.val.2) e)

theorem lift_edge_surj (e : GlobalEdge k) : ∃ i a, liftEdge i a = e :=
  ⟨e.val.1,⟨e.val.2,Finset.mem_univ _⟩,rfl⟩

def Stack.point (v : Vert k) := (L.localDrawing v.1).curves.place v.2

theorem Stack.point_inj : Function.Injective L.point := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hij := L.separate i j _ (Or.inl ⟨a,h⟩) (Or.inl ⟨b,rfl⟩)
  subst j
  exact Prod.ext rfl ((L.localDrawing i).curves.place.injective h)

def Stack.curves : CurveSystem (copies k) Finset.univ where
  place := ⟨L.point,L.point_inj⟩
  arc := fun e => (L.localDrawing e.val.1).curves.arc ⟨e.val.2,Finset.mem_univ _⟩
  begin_at := fun e => (L.localDrawing e.val.1).curves.begin_at _
  end_at := fun e => (L.localDrawing e.val.1).curves.end_at _
  avoid_vertices := by
    rintro e ⟨i,a⟩ ⟨t,ht,ht',he⟩
    have h := L.separate e.val.1 i _ (Or.inr ⟨⟨e.val.2,Finset.mem_univ _⟩,t,he⟩) (Or.inl ⟨a,rfl⟩)
    subst i
    exact (L.localDrawing e.val.1).curves.avoid_vertices _ a ⟨t,ht,ht',he⟩

theorem Stack.same {i j : Fin k} {a b : LocalEdge} {p : Plane}
    (hi : (L.curves.arc (liftEdge i a)).interiorContains p)
    (hj : (L.curves.arc (liftEdge j b)).interiorContains p) : i = j := by
  obtain ⟨t,_,_,ht⟩ := hi
  obtain ⟨u,_,_,hu⟩ := hj
  exact L.separate i j p (Or.inr ⟨a,t,ht⟩) (Or.inr ⟨b,u,hu⟩)

theorem Stack.same_proper {i j : Fin k} {a b : LocalEdge} {p : Plane}
    (h : L.curves.Proper (liftEdge i a) (liftEdge j b) p) : i = j := by
  obtain ⟨_,_,⟨t,_,_,ht⟩,⟨u,_,_,hu⟩,_⟩ := h
  exact L.separate i j p (Or.inr ⟨a,t,ht⟩) (Or.inr ⟨b,u,hu⟩)

def Stack.idx (i : Fin k) : Fin (L.localDrawing i).crossings :=
  ⟨0,by rw [L.count]; exact Nat.zero_lt_one⟩

def Stack.event (i : Fin k) : L.curves.Crossing where
  first := liftEdge i ((L.localDrawing i).event (L.idx i)).first
  second := liftEdge i ((L.localDrawing i).event (L.idx i)).second
  distinct := (lift_edge_inj i).ne ((L.localDrawing i).event (L.idx i)).distinct
  location := ((L.localDrawing i).event (L.idx i)).location
  proper := ((L.localDrawing i).event (L.idx i)).proper

def Stack.drawing : Drawing (copies k) Finset.univ where
  curves := L.curves
  all_meetings_proper := by
    intro e f hef p he hf
    obtain ⟨i,a,rfl⟩ := lift_edge_surj e
    obtain ⟨j,b,rfl⟩ := lift_edge_surj f
    obtain rfl := L.same he hf
    exact (L.localDrawing i).all_meetings_proper a b (fun h => hef (congrArg _ h)) p he hf
  no_triple := by
    intro e f g hef hfg hge p he hf hg
    obtain ⟨i,a,rfl⟩ := lift_edge_surj e
    obtain ⟨j,b,rfl⟩ := lift_edge_surj f
    obtain ⟨m,c,rfl⟩ := lift_edge_surj g
    obtain rfl := L.same he hf
    obtain rfl := L.same he hg
    exact (L.localDrawing i).no_triple a b c (fun h => hef (congrArg _ h))
      (fun h => hfg (congrArg _ h)) (fun h => hge (congrArg _ h)) p he hf hg
  crossings := k
  event := L.event
  no_duplicates := by
    intro i j h
    apply L.separate i j (L.event j).location
    · change (L.event i).location = (L.event j).location at h
      rw [← h]
      exact crossing_in_picture _ _
    · exact crossing_in_picture _ _
  all_recorded := by
    intro e f hef p he
    obtain ⟨i,a,rfl⟩ := lift_edge_surj e
    obtain ⟨j,b,rfl⟩ := lift_edge_surj f
    obtain rfl := L.same_proper he
    obtain ⟨t,ht,h⟩ :=
      (L.localDrawing i).all_recorded a b (fun h => hef (congrArg _ h)) p he
    have ht' : t = L.idx i := by
      apply Fin.ext
      have hi := t.isLt.trans_le (L.count i).le
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst t
    refine ⟨i,ht,?_⟩
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg (liftEdge i) h₁,congrArg (liftEdge i) h₂⟩
    · exact Or.inr ⟨congrArg (liftEdge i) h₁,congrArg (liftEdge i) h₂⟩

theorem sharp_example (k : ℕ) :
    (kuratowskiSets (copies k) Finset.univ).card = k ∧
    (∃ D : Drawing (copies k) Finset.univ, D.crossings = k) ∧
    (∀ D : Drawing (copies k) Finset.univ, k ≤ D.crossings) := by
  obtain ⟨S⟩ := exists_stack k
  exact ⟨exact_count k,⟨S.drawing,rfl⟩,lower⟩

end
end Kuratowski.PL.Sharp
