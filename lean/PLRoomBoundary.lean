import PLRoomKnots
import Mathlib.Data.Finset.Sort

/-! Initial cyclic signed-dart book supplied by the actual strict sorted knot
vertices. There are no assumed cyclic endpoint equations. -/
namespace Kuratowski.PLRoomBoundary

open PLRoomKnots PLParabolaRoom RoomSignGeometry ParabolaCut DartSignRun DartInterior
open DartContactCount ClipCyclic

def stepsFrom {α : Type*} (x : α) : List α→List (α×α)
  | [] => []
  | y::ys => (x,y)::stepsFrom y ys

def steps {α : Type*} : List α→List (α×α)
  | [] => []
  | x::xs => stepsFrom x xs

def lastFrom {α : Type*} (x : α) : List α→α
  | [] => x
  | y::ys => lastFrom y ys

theorem stepsFrom_append {α : Type*} (x : α) (xs ys : List α) :
    stepsFrom x (xs++ys)=stepsFrom x xs++stepsFrom (lastFrom x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys' ih => simp only [List.cons_append,stepsFrom,lastFrom,ih]

theorem stepsFrom_map {α β : Type*} (f : α→β) (x : α) (xs : List α) :
    stepsFrom (f x) (xs.map f)=(stepsFrom x xs).map (fun e => (f e.1,f e.2)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,stepsFrom,ih]

theorem lastFrom_mem {α : Type*} (x : α) (xs : List α) :
    lastFrom x xs ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp [lastFrom]
  | cons y ys ih => exact List.mem_cons_of_mem _ (ih y)

theorem lastFrom_map {α β : Type*} (f : α→β) (x : α) (xs : List α) :
    lastFrom (f x) (xs.map f)=f (lastFrom x xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simpa only [List.map_cons,lastFrom] using ih y

theorem lastFrom_ge (x : ℝ) (xs : List ℝ) (h : (x::xs).Pairwise (·<·)) :
    ∀ z∈x::xs, z≤lastFrom x xs := by
  induction xs generalizing x with
  | nil => simp [lastFrom]
  | cons y ys ih =>
    intro z hz
    obtain (rfl|hz) := List.mem_cons.mp hz
    · have H := (List.pairwise_cons.mp h).1 y (by simp)
      exact le_trans H.le (ih y (List.pairwise_cons.mp h).2 y (by simp))
    · exact ih y (List.pairwise_cons.mp h).2 z hz

theorem pairwise_strict (xs : List ℝ) (h : xs.Pairwise (·≤·)) (hn : xs.Nodup) :
    xs.Pairwise (·<·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    rw [List.nodup_cons] at hn
    exact ⟨fun y hy => lt_of_le_of_ne (h.1 y hy)
      (fun E => hn.1 (E ▸ hy)), ih h.2 hn.2⟩

theorem steps_mem_iff (xs : List ℝ) (h : xs.Pairwise (·<·)) (a b : ℝ) :
    (a,b)∈steps xs ↔ a∈xs ∧ b∈xs ∧ a<b ∧ ∀ z∈xs, z≤a ∨ b≤z := by
  induction xs with
  | nil => simp [steps]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [steps,stepsFrom,List.not_mem_nil,List.mem_singleton,false_iff]
      rintro ⟨rfl,rfl,P,_⟩
      exact (lt_irrefl _) P
    | cons y ys =>
      have H := List.pairwise_cons.mp h
      have HY := List.pairwise_cons.mp H.2
      have hxy := H.1 y (by simp)
      have headLeast : ∀ t∈y::ys,y≤t := by
        intro t ht
        rcases List.mem_cons.mp ht with (rfl|ht)
        · exact le_rfl
        · exact (HY.1 t ht).le
      change (a,b)∈(x,y)::steps (y::ys) ↔ _
      rw [List.mem_cons,ih H.2]
      constructor
      · rintro (E|⟨ha,hb,hab,hs⟩)
        · have ea : a=x := congrArg Prod.fst E
          have eb : b=y := congrArg Prod.snd E
          subst a; subst b
          refine ⟨by simp,by simp,hxy,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with (rfl|hz)
          · exact Or.inl le_rfl
          · exact Or.inr (headLeast z hz)
        · refine ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hab,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with (rfl|hz)
          · exact Or.inl (H.1 _ ha).le
          · exact hs z hz
      · rintro ⟨ha,hb,hab,hs⟩
        rcases List.mem_cons.mp ha with (rfl|ha)
        · have hB : b∈y::ys := by
            rcases List.mem_cons.mp hb with (rfl|hb)
            · exact False.elim ((lt_irrefl _) hab)
            · exact hb
          have C := hs y (by simp)
          have C' : b≤y := C.resolve_left (not_le_of_gt hxy)
          exact Or.inl (Prod.ext rfl (le_antisymm C' (headLeast b hB)))
        · have hXA := H.1 a ha
          have hB : b∈y::ys := by
            rcases List.mem_cons.mp hb with (rfl|hb)
            · exact False.elim ((not_lt_of_ge hXA.le) hab)
            · exact hb
          exact Or.inr ⟨ha,hB,hab,fun z hz => hs z (List.mem_cons_of_mem _ hz)⟩

noncomputable def orderedKnots (K : Knots) : List ℝ := K.points.sort

theorem ordered_mem (K : Knots) (x : ℝ) : x∈orderedKnots K ↔ x∈K.points :=
  Finset.mem_sort _

theorem ordered_strict (K : Knots) : (orderedKnots K).Pairwise (·<·) :=
  pairwise_strict _ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

noncomputable def orderedFloor (K : Knots) : Floor :=
  ⟨K.left,K.right,K.high,steps (orderedKnots K)⟩

theorem mem_ordered_floor (K : Knots) (e : Pair) :
    e∈(orderedFloor K).lower ↔ e∈K.floor.lower := by
  rcases e with ⟨a,b⟩
  rw [K.mem_lower]
  change (a,b)∈steps (orderedKnots K) ↔ _
  rw [steps_mem_iff _ (ordered_strict K)]
  simp only [ordered_mem,Knots.Adjacent]

theorem ordered_shape (K : Knots) : Shape (orderedFloor K) := by
  have H := K.shape
  refine ⟨H.width,H.leftRoof,H.rightRoof,?_,?_,?_,?_,?_⟩
  · exact fun e he => H.ordered e ((mem_ordered_floor K e).mp he)
  · obtain ⟨v,hv⟩ := H.leftEdge
    exact ⟨v,(mem_ordered_floor K _).mpr hv⟩
  · obtain ⟨u,hu⟩ := H.rightEdge
    exact ⟨u,(mem_ordered_floor K _).mpr hu⟩
  · intro x hx hX
    obtain ⟨e,he,hE,hE'⟩ := H.cover x hx hX
    exact ⟨e,(mem_ordered_floor K e).mpr he,hE,hE'⟩
  · exact fun e he q hq => H.noCrossKnot e ((mem_ordered_floor K _).mp he)
      q ((mem_ordered_floor K _).mp hq)

theorem ordered_fit (K : Knots) {c : Chord K.high} (H : Fits K.floor c) :
    Fits (orderedFloor K) c := by
  refine ⟨H.highEq,H.leftFits,H.rightFits,?_,?_,?_,?_,?_,?_⟩
  · exact fun e he => H.ordered e ((mem_ordered_floor K _).mp he)
  · exact fun e he => H.leftOutside e ((mem_ordered_floor K _).mp he)
  · exact fun e he => H.rightOutside e ((mem_ordered_floor K _).mp he)
  · exact fun e he => H.noOneSide e ((mem_ordered_floor K _).mp he)
  · obtain ⟨v,hl,hr,hv⟩ := H.leftNeighbor
    exact ⟨v,hl,hr,(mem_ordered_floor K _).mpr hv⟩
  · obtain ⟨v,hl,hr,hv⟩ := H.rightNeighbor
    exact ⟨v,hl,hr,(mem_ordered_floor K _).mpr hv⟩

def parabola (x : ℝ) : Plane := (x,x^2)
def toSegment (p : Plane×Plane) : Segment Plane := ⟨p.1,p.2⟩

theorem ordered_ends (K : Knots) :
    ∃ ys, orderedKnots K=K.left::ys ∧ lastFrom K.left ys=K.right := by
  generalize he : orderedKnots K=l
  have H := ordered_strict K
  rw [he] at H
  have hL : K.left∈l := he ▸ (ordered_mem K _).mpr K.left_mem
  have hR : K.right∈l := he ▸ (ordered_mem K _).mpr K.right_mem
  rcases l with _|⟨x,ys⟩
  · simp at hL
  have hX : x∈K.points := (ordered_mem K _).mp (he.symm ▸ (List.mem_cons_self : x∈x::ys))
  have h₀ : x=K.left := by
    rcases List.mem_cons.mp hL with (h|h)
    · exact h.symm
    · exact False.elim ((not_lt_of_ge (K.bounds _ hX).1) ((List.pairwise_cons.mp H).1 _ h))
  subst x
  refine ⟨ys,rfl,le_antisymm ?_ (lastFrom_ge _ _ H _ hR)⟩
  exact (K.bounds _ ((ordered_mem K _).mp (he.symm ▸ lastFrom_mem K.left ys))).2

theorem physical_steps_chain (x : Plane) (xs : List Plane) :
    ((stepsFrom x xs).map toSegment).IsChain (linked id) := by
  induction xs generalizing x with
  | nil => exact List.IsChain.nil
  | cons y ys ih =>
    cases ys with
    | nil => exact List.IsChain.singleton _
    | cons z zs =>
      simp only [stepsFrom,List.map_cons]
      exact List.isChain_cons_cons.mpr ⟨rfl,ih y⟩

theorem head_step {x : Plane} {xs : List Plane} {a : Segment Plane}
    (h : a∈((stepsFrom x xs).map toSegment).head?) : a.start=x := by
  cases xs with
  | nil => simp [stepsFrom] at h
  | cons y ys =>
    simp only [stepsFrom,List.map_cons,List.head?_cons,Option.mem_some_iff] at h
    cases h
    rfl

theorem last_step {x : Plane} {xs : List Plane} {a : Segment Plane}
    (h : a∈((stepsFrom x xs).map toSegment).getLast?) : a.finish=lastFrom x xs := by
  induction xs generalizing x with
  | nil => simp [stepsFrom] at h
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [stepsFrom,List.map_cons,List.map_nil,List.getLast?_singleton,Option.mem_some_iff] at h
      cases h
      rfl
    | cons z zs =>
      simp only [stepsFrom,List.map_cons,List.getLast?_cons_cons] at h
      exact ih h

theorem lastFrom_append_one {α : Type*} (xs : List α) (u v : α) :
    lastFrom u (xs++[v])=v := by
  induction xs generalizing u with
  | nil => rfl
  | cons c cs ih => exact ih c

theorem closed_steps_cyclic (x : Plane) (xs : List Plane) :
    Cyclic (linked id) ((stepsFrom x (xs++[x])).map toSegment) := by
  refine ⟨physical_steps_chain _ _,?_⟩
  intro a ha b hb
  have A := last_step ha
  have B := head_step hb
  rw [lastFrom_append_one] at A
  exact A.trans B.symm

theorem ordered_boundary_eq (K : Knots) :
    ∃ ys, (orderedFloor K).boundary =
      (stepsFrom (parabola K.left) (ys++[parabola K.left])).map toSegment := by
  obtain ⟨ys,he,hLast⟩ := ordered_ends K
  refine ⟨ys.map parabola++[(K.right,K.high),(K.left,K.high)],?_⟩
  change (steps (orderedKnots K)).map lowerEdge ++ _ =
    (stepsFrom (parabola K.left) ((ys.map parabola++_)++_)).map toSegment
  rw [he,List.append_assoc,stepsFrom_append,lastFrom_map,hLast,List.map_append,stepsFrom_map]
  simp only [steps, stepsFrom,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.map_map]
  rfl

/-- The actual ordered lower sides and wall/roof sides form one cyclic chain. -/
theorem ordered_boundary_cyclic (K : Knots) :
    Cyclic (linked id) (orderedFloor K).boundary := by
  obtain ⟨ys,he⟩ := ordered_boundary_eq K
  rw [he]
  exact closed_steps_cyclic _ _

end Kuratowski.PLRoomBoundary

#print axioms Kuratowski.PLRoomBoundary.ordered_boundary_cyclic
