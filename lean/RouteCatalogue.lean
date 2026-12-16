import FiniteRoutes
import RouteGeodesic

/-! Route catalogue interface and the only two literal split-cube exceptions. -/
namespace Kuratowski.RouteCatalogue
open FiniteRoutes

def isBlock (p c : Route) : Bool :=
  (List.range (p.length+1)).any fun i => ((p.drop i).take c.length) == c

def commonBlock (p q : Route) : Bool :=
  let c := p.filter q.contains
  let d := q.filter p.contains
  (c == d || c == d.reverse) && isBlock p c && isBlock q d

def undirected (p q : Route) : Bool := p == q || p == q.reverse

def unorderedRoutes (p q p' q' : Route) : Bool :=
  (undirected p p' && undirected q q') || (undirected q p' && undirected p q')

def splitU (p q : Route) : Bool := unorderedRoutes p q [0,1,5] [0,4,5]
def splitV (p q : Route) : Bool := unorderedRoutes p q [0,3,7] [0,4,7]

def markRoute5 (i j : Side × Face) : Route :=
  if i.2 == j.2 then [i.2] else [i.2, mid i.1 j.1 i.2 j.2, j.2]

def nodeRoutes5 : List Route :=
  ids5.flatMap fun i => (List.range 5).flatMap fun x => short3 g5 i (target k5 x)

def markRoutes5 : List Route :=
  carriers5.flatMap fun i => carriers5.map (markRoute5 i)

def allRoutes5 : List Route := (nodeRoutes5 ++ markRoutes5).eraseDups

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem k5_route_pair_check :
    (allRoutes5.all fun p => allRoutes5.all fun q =>
      commonBlock p q || splitU p q || splitV p q) = true := by decide

theorem k5_route_pair {p q : Route} (hp : p ∈ allRoutes5) (hq : q ∈ allRoutes5) :
    commonBlock p q = true ∨ splitU p q = true ∨ splitV p q = true := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp k5_route_pair_check p hp) q hq
  simpa [Bool.or_eq_true,or_assoc] using hh

theorem k5_node_mem {i x : Nat} {p : Route} (hi : i ∈ ids5) (hx : x < 5)
    (hp : p ∈ short3 g5 i (target k5 x)) : p ∈ allRoutes5 := by
  simp only [allRoutes5,List.mem_eraseDups,List.mem_append,nodeRoutes5,List.mem_flatMap]
  exact .inl ⟨i,hi,x,List.mem_range.mpr hx,hp⟩

theorem k5_mark_mem {i j : Side × Face} (hi : i ∈ carriers5) (hj : j ∈ carriers5) :
    markRoute5 i j ∈ allRoutes5 := by
  simp only [allRoutes5,List.mem_eraseDups,List.mem_append,markRoutes5,List.mem_flatMap,
    List.mem_map]
  exact .inr ⟨i,hi,j,hj,rfl⟩

/-- Literal side carrying each inner-route mouth and its marked endpoint. -/
def splitPortRule (i j : Side × Face) : Bool :=
  let p := markRoute5 i j
  let u := if i.2 == 5 then i.1 else j.1
  let v := if i.2 == 7 then i.1 else j.1
  if undirected p [0,1,5] then u == side 1 2 && routeLabels g5 [5,1] == [u]
  else if undirected p [0,4,5] then
    (u == side 1 4 || u == side 2 4) && routeLabels g5 [5,4] == [side 1 4]
  else if undirected p [0,3,7] then v == side 0 3 && routeLabels g5 [7,3] == [v]
  else if undirected p [0,4,7] then
    (v == side 0 4 || v == side 3 4) && routeLabels g5 [7,4] == [side 0 4]
  else true

theorem k5_split_port_check :
    (carriers5.all fun i => carriers5.all fun j => splitPortRule i j) = true := by decide

theorem k5_split_port {i j : Side × Face} (hi : i ∈ carriers5) (hj : j ∈ carriers5) :
    splitPortRule i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp k5_split_port_check i hi) j hj

def inside (a b x : Nat) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def alternate (a b c d : Nat) : Prop :=
  (inside a b c ∧ ¬ inside a b d) ∨ (¬ inside a b c ∧ inside a b d)

/-- A cut before one side of a boundary room makes that side a contiguous
half-open interval. A thread with both ports in it cannot alternate with
a thread whose two ports are outside, regardless of internal slot order. -/
theorem one_side_no_alternation {lo hi a b c d : Nat}
    (hal : lo ≤ a) (hah : a < hi) (hbl : lo ≤ b) (hbh : b < hi)
    (hc : c < lo ∨ hi ≤ c) (hd : d < lo ∨ hi ≤ d) :
    ¬ alternate a b c d := by
  have hc' : ¬ inside a b c := by unfold inside; omega
  have hd' : ¬ inside a b d := by unfold inside; omega
  simp [alternate,hc',hd']

/-- The two split alternatives have no crossing at their later U/V room
provided the boundary readings realize the certified single-side separation. -/
theorem split_route_end_no_alternation {p q : Route} (_split : splitU p q = true ∨ splitV p q = true)
    {lo hi a b c d : Nat}
    (ports_inner : (lo ≤ a ∧ a < hi) ∧ (lo ≤ b ∧ b < hi))
    (ports_outer : (c < lo ∨ hi ≤ c) ∧ (d < lo ∨ hi ≤ d)) :
    ¬ alternate a b c d :=
  one_side_no_alternation ports_inner.1.1 ports_inner.1.2 ports_inner.2.1 ports_inner.2.2
    ports_outer.1 ports_outer.2

/-- Terminals of length-two routes are separated by their last approach
when assembling the abstract source tree at a fixed K5 mark. -/
def terminalCopies5 (p : Route) : List (Face × Option Face) :=
  match p with
  | [s,m,t] => [(s,none),(m,none),(t,some m)]
  | _ => p.map fun f => (f,none)

def sourceTreePair (p q : Route) : Bool :=
  let u := terminalCopies5 p
  let v := terminalCopies5 q
  let a := u.filter v.contains
  let b := v.filter u.contains
  a == b && u.take a.length == a && v.take b.length == b

theorem k5_source_tree_check :
    (allRoutes5.all fun p => allRoutes5.all fun q =>
      if p.head? == q.head? then sourceTreePair p q else true) = true := by decide

theorem k5_source_tree_pair {p q : Route} (hp : p ∈ allRoutes5) (hq : q ∈ allRoutes5)
    (hs : p.head? = q.head?) : sourceTreePair p q = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp k5_source_tree_check p hp) q hq
  simpa [hs] using h

#print axioms k5_route_pair_check
#print axioms k5_split_port_check
#print axioms k5_source_tree_check

namespace ShortRouteProjection
open RouteGeodesic

variable {E : Type} {g : Dual} {R : E → Bool → Nat}

/-- Exact compatibility means that adjacency in the face table is the same
as having the two ends of an actual physical strip. -/
def Compatible (g : Dual) (R : E → Bool → Nat) : Prop :=
  ∀ x y, y ∈ neighbors g x ↔ ∃ e b, R e b = x ∧ R e (!b) = y

theorem to_simpleOf {s t : Nat} {p : Word E}
    (cp : Compatible g R) (h : Traverses R s p t) (hs : Simple R s p) :
    SimpleOf g p.length s (rooms R s p) := by
  induction h with
  | nil => exact .base _
  | cons e b _ ih =>
    exact .step ((cp _ _).mpr ⟨e,b,rfl,rfl⟩) (List.nodup_cons.mp hs).1
      (ih (List.nodup_cons.mp hs).2)

theorem last_room {s t : Nat} {p : Word E} (h : Traverses R s p t) :
    (rooms R s p).getLastD 0 = t := by
  induction h with
  | nil => rfl
  | cons e b _ ih =>
    simpa [rooms] using ih

theorem of_simpleOf {n s : Nat} {l : Route}
    (cp : Compatible g R) (h : SimpleOf g n s l) :
    ∃ p t, Traverses R s p t ∧ Simple R s p ∧ p.length = n ∧ rooms R s p = l := by
  induction h with
  | base s => exact ⟨[],s,.nil s,by simp [Simple,rooms],rfl,rfl⟩
  | @step n s t l hn hns _ ih =>
    obtain ⟨e,b,he,hb⟩ := (cp s t).mp hn
    obtain ⟨p,u,hp,hs,hp',hl⟩ := ih
    refine ⟨(e,b)::p,u,?_,?_,by simp [hp'],?_⟩
    · exact he ▸ Traverses.cons e b (hb.symm ▸ hp)
    · change (s :: rooms R (R e (!b)) p).Nodup
      rw [hb,hl]
      exact List.nodup_cons.mpr ⟨hns,hl ▸ hs⟩
    · change s :: rooms R (R e (!b)) p = s :: l
      rw [hb,hl]

theorem of_pathsAt {n s : Nat} {goal : List Face} {l : Route}
    (cp : Compatible g R) (h : l ∈ pathsAt g s goal n) :
    ∃ p t, Traverses R s p t ∧ Simple R s p ∧ p.length = n ∧
      rooms R s p = l ∧ t ∈ goal := by
  simp only [pathsAt,List.mem_filter] at h
  obtain ⟨p,t,hp,hs,hn,hl⟩ := of_simpleOf cp ((mem_simpleFrom _ _ _ _).mp h.1)
  have he := last_room hp
  rw [hl] at he
  exact ⟨p,t,hp,hs,hn,hl,he ▸ List.contains_iff_mem.mp h.2⟩

theorem short3_to_pathsAt {s : Nat} {goal : List Face} {l : Route}
    (h : l ∈ short3 g s goal) :
    ∃ n ≤ 3, l ∈ pathsAt g s goal n := by
  dsimp only [short3] at h
  split at h
  · split at h
    · split at h
      · exact ⟨3,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  · exact ⟨0,by decide,h⟩

/-- Connect any actual uniquely minimizing route, using the common binary price,
to the exhaustive finite route catalogue once a route of at most three steps
has been checked. The comparison is against every physical walk. -/
theorem optimal_in_short3 {s t k : Nat} {rank : E → Nat}
    {goal : List Face} {p : Word E} (cp : Compatible g R)
    (inj : Function.Injective rank) (hr : ∀ i, rank i < k)
    (ge : UniqueTo R (price k rank) (· ∈ goal) s p t)
    (short_exists : ∃ l, l ∈ short3 g s goal) :
    rooms R s p ∈ short3 g s goal := by
  let w := price k rank
  have pos : ∀ i, 0 < w i := fun i => Nat.add_pos_left (Nat.two_pow_pos _) _
  have ps := ge.simple pos
  obtain ⟨l,hl⟩ := short_exists
  obtain ⟨n,hn,hl⟩ := short3_to_pathsAt hl
  obtain ⟨q,u,hq,qs,hqn,_,hu⟩ := of_pathsAt cp hl
  have ll := primary_bound ge.walk hq ps qs inj hr (ge.optimal hq hu)
  have hp : rooms R s p ∈ pathsAt g s goal p.length := by
    refine List.mem_filter.mpr ⟨(mem_simpleFrom _ _ _ _).mpr (to_simpleOf cp ge.walk ps),?_⟩
    rw [last_room ge.walk]
    exact List.contains_iff_mem.mpr ge.final
  refine mem_short3_of_minimal (by omega) hp ?_
  intro m hm
  cases eq : pathsAt g s goal m with
  | nil => rfl
  | cons r rs =>
    have h : r ∈ pathsAt g s goal m := eq ▸ List.mem_cons_self
    obtain ⟨v,x,hv,vs,hv',_,hx⟩ := of_pathsAt cp h
    have := primary_bound ge.walk hv ps vs inj hr (ge.optimal hv hx)
    omega

end ShortRouteProjection

#print axioms ShortRouteProjection.optimal_in_short3

namespace ConcreteDual
open RouteGeodesic ShortRouteProjection

def physicalPairs (g : Dual) : List (Face × Face) :=
  (List.range g.length).flatMap fun x => ((neighbors g x).filter (fun y => x < y)).map (x,·)

def orderPairs (g : Dual) (front back : List (Face × Face)) : List (Face × Face) :=
  front ++ (physicalPairs g).filter (fun e => !(front.contains e || back.contains e)) ++ back

def mouth (es : List (Face × Face)) (i : Fin es.length) (b : Bool) : Face :=
  if b then es[i.1].2 else es[i.1].1

def bounded (g : Dual) (es : List (Face × Face)) : Bool :=
  (List.finRange es.length).all fun i =>
    mouth es i false < g.length && mouth es i true < g.length &&
    mouth es i false != mouth es i true

def tableCheck (g : Dual) (es : List (Face × Face)) : Bool :=
  (List.range g.length).all fun x =>
    ((neighbors g x).all fun y => y < g.length) &&
    (List.range g.length).all fun y =>
      (neighbors g x).contains y ==
        ((List.finRange es.length).any fun i =>
          [false,true].any fun b => mouth es i b == x && mouth es i (!b) == y)

theorem bounded_mouth {g : Dual} {es : List (Face × Face)} (hc : bounded g es = true)
    (i : Fin es.length) (b : Bool) : mouth es i b < g.length := by
  have hh := List.all_eq_true.mp hc i (by simp)
  have hh' : mouth es i false < g.length ∧ mouth es i true < g.length ∧
      mouth es i false ≠ mouth es i true := by
    simpa [Bool.and_eq_true,and_assoc] using hh
  cases b
  · exact hh'.1
  · exact hh'.2.1

theorem sep_of_bounded {g : Dual} {es : List (Face × Face)} (hc : bounded g es = true)
    (i : Fin es.length) : mouth es i false ≠ mouth es i true := by
  have hh := List.all_eq_true.mp hc i (by simp)
  have hh' : mouth es i false < g.length ∧ mouth es i true < g.length ∧
      mouth es i false ≠ mouth es i true := by
    simpa [Bool.and_eq_true,and_assoc] using hh
  exact hh'.2.2

theorem compatible_of_checks {g : Dual} {es : List (Face × Face)}
    (hb : bounded g es = true) (hc : tableCheck g es = true) :
    Compatible g (mouth es) := by
  intro x y
  have small (hx : x < g.length) (hy : y < g.length) :
      y ∈ neighbors g x ↔ ∃ e b, mouth es e b = x ∧ mouth es e (!b) = y := by
    have hh := List.all_eq_true.mp hc x (List.mem_range.mpr hx)
    rw [Bool.and_eq_true] at hh
    have h := List.all_eq_true.mp hh.2 y (List.mem_range.mpr hy)
    rw [← List.contains_iff_mem, beq_iff_eq.mp h]
    simp only [List.any_eq_true, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false,Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e,b,_,h₁,h₂⟩
      exact ⟨e,b,h₁,h₂⟩
    · rintro ⟨e,b,h₁,h₂⟩
      exact ⟨e,b,by cases b <;> simp,h₁,h₂⟩
  constructor
  · intro hn
    have hx : x < g.length := by
      by_cases h : x < g.length
      · exact h
      · have : g[x]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
        simp [neighbors,this] at hn
    have h := List.all_eq_true.mp hc x (List.mem_range.mpr hx)
    rw [Bool.and_eq_true] at h
    have hy : y < g.length := by simpa using List.all_eq_true.mp h.1 y hn
    exact (small hx hy).mp hn
  · rintro ⟨e,b,rfl,rfl⟩
    exact (small (bounded_mouth hb e b) (bounded_mouth hb e (!b))).mpr ⟨e,b,rfl,rfl⟩

def strips1 := orderPairs g331 [(0,5),(4,5)] []
def strips2 := orderPairs g332 [(0,1),(1,2)] [(6,7)]

theorem modeI_bounded : bounded g331 strips1 = true := by decide
theorem modeII_bounded : bounded g332 strips2 = true := by decide
theorem modeI_table : tableCheck g331 strips1 = true := by decide
theorem modeII_table : tableCheck g332 strips2 = true := by decide

theorem modeI_compatible : Compatible g331 (mouth strips1) :=
  compatible_of_checks modeI_bounded modeI_table

theorem modeII_compatible : Compatible g332 (mouth strips2) :=
  compatible_of_checks modeII_bounded modeII_table

theorem route_for_goal {g : Dual} {es : List (Face × Face)}
    (hb : bounded g es = true) (hc : tableCheck g es = true)
    {s : Nat} {goal : List Face} (h : (short3 g s goal).isEmpty = false) :
    ∃ p t, UniqueTo (mouth es) (price es.length Fin.val) (· ∈ goal) s p t ∧
      rooms (mouth es) s p ∈ short3 g s goal := by
  let R := mouth es
  have cp := compatible_of_checks hb hc
  have exists_short : ∃ l, l ∈ short3 g s goal := by
    cases he : short3 g s goal with
    | nil => simp [he] at h
    | cons l q => exact ⟨l,List.mem_cons_self⟩
  have exists_short' := exists_short
  obtain ⟨l,hl⟩ := exists_short'
  obtain ⟨n,_,hl⟩ := short3_to_pathsAt hl
  obtain ⟨q,u,hq,_,_,_,hu⟩ := of_pathsAt cp hl
  have inj : Function.Injective (Fin.val : Fin es.length → Nat) := fun _ _ he => Fin.ext he
  obtain ⟨p,t,hp⟩ := unique_to_exists (R := R) (k := es.length) (sep_of_bounded hb)
    inj (fun i => i.2) ⟨q,u,hq,hu⟩
  exact ⟨p,t,hp,optimal_in_short3 cp inj (fun i => i.2) hp exists_short⟩

def rowsReach (g : Dual) (starts : List Face) (goals : List (List Face)) : Bool :=
  starts.all fun s => goals.all fun goal => !(short3 g s goal).isEmpty

def rowGoals (fs : FaceCycles) (starts : List Face) : List (List Face) :=
  ((List.range 6).map (target fs)) ++ (starts.map fun i => [i])

theorem modeI_reach : rowsReach g331 [0,4,5] (rowGoals k331 [0,4,5]) = true := by decide
theorem modeII_reach : rowsReach g332 mode2IDs (rowGoals k332 mode2IDs) = true := by decide

theorem chosenModeI {s : Face} {goal : List Face} (hs : s ∈ [0,4,5])
    (hg : goal ∈ rowGoals k331 [0,4,5]) :
    ∃ p t, UniqueTo (mouth strips1) (price strips1.length Fin.val) (· ∈ goal) s p t ∧
      rooms (mouth strips1) s p ∈ short3 g331 s goal := by
  refine route_for_goal modeI_bounded modeI_table ?_
  simpa using List.all_eq_true.mp (List.all_eq_true.mp modeI_reach s hs) goal hg

theorem chosenModeII {s : Face} {goal : List Face} (hs : s ∈ mode2IDs)
    (hg : goal ∈ rowGoals k332 mode2IDs) :
    ∃ p t, UniqueTo (mouth strips2) (price strips2.length Fin.val) (· ∈ goal) s p t ∧
      rooms (mouth strips2) s p ∈ short3 g332 s goal := by
  refine route_for_goal modeII_bounded modeII_table ?_
  simpa using List.all_eq_true.mp (List.all_eq_true.mp modeII_reach s hs) goal hg

end ConcreteDual

#print axioms ConcreteDual.chosenModeI
#print axioms ConcreteDual.chosenModeII

namespace ConcreteDual
open RouteGeodesic ShortRouteProjection

def facePrice (es : List (Face × Face)) (a b : Face) : Nat :=
  price es.length id (es.idxOf (min a b,max a b))

def faceScore (es : List (Face × Face)) (p : Route) : Nat :=
  ((pairSteps p).map (fun (a,b) => facePrice es a b)).sum

def pricedCandidates (es : List (Face × Face)) (ps : List Route) : List Route :=
  ps.filter fun p => ps.all fun q => faceScore es p ≤ faceScore es q

def sortedPairs (es : List (Face × Face)) : Prop :=
  ∀ i : Fin es.length, es[i.1].1 < es[i.1].2

theorem facePrice_mouth {es : List (Face × Face)} (ne : es.Nodup) (hs : sortedPairs es)
    (i : Fin es.length) (b : Bool) :
    facePrice es (mouth es i b) (mouth es i (!b)) = price es.length Fin.val i := by
  have ee : (min (mouth es i b) (mouth es i (!b)), max (mouth es i b) (mouth es i (!b))) =
      es[i.1] := by
    have hh := Nat.le_of_lt (hs i)
    cases b
    · simp [mouth,Nat.min_eq_left hh,Nat.max_eq_right hh]
    · simp [mouth,Nat.min_eq_right hh,Nat.max_eq_left hh]
  simp [facePrice,ee,ne.idxOf_getElem,price]

theorem score_eq_cost {es : List (Face × Face)} {s t : Nat} {p : Word (Fin es.length)}
    (ne : es.Nodup) (hs : sortedPairs es) (h : Traverses (mouth es) s p t) :
    faceScore es (rooms (mouth es) s p) = cost (price es.length Fin.val) p := by
  induction h with
  | nil => rfl
  | cons e b _ ih =>
    rw [rooms_cons]
    simp only [rooms,faceScore,pairSteps,List.map_cons,List.sum_cons,cost_cons] at ih ⊢
    rw [facePrice_mouth ne hs,ih]

theorem optimal_in_pricedCandidates {g : Dual} {es : List (Face × Face)} {s t : Nat}
    {goal : List Face} {p : Word (Fin es.length)}
    (hb : bounded g es = true) (hc : tableCheck g es = true)
    (ne : es.Nodup) (hs : sortedPairs es)
    (ge : UniqueTo (mouth es) (price es.length Fin.val) (· ∈ goal) s p t)
    (short_exists : ∃ l, l ∈ short3 g s goal) :
    rooms (mouth es) s p ∈ pricedCandidates es (short3 g s goal) := by
  have cp := compatible_of_checks hb hc
  have inj : Function.Injective (Fin.val : Fin es.length → Nat) := fun _ _ he => Fin.ext he
  refine List.mem_filter.mpr ⟨optimal_in_short3 cp inj (fun i => i.2) ge short_exists,?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨n,_,hn⟩ := short3_to_pathsAt hl
  obtain ⟨q,u,hq,_,_,rfl,hu⟩ := of_pathsAt cp hn
  simpa [score_eq_cost ne hs ge.walk,score_eq_cost ne hs hq] using ge.optimal hq hu

theorem modeI_nodup : strips1.Nodup := by decide
theorem modeII_nodup : strips2.Nodup := by decide
theorem modeI_sorted : sortedPairs strips1 := by unfold sortedPairs; decide
theorem modeII_sorted : sortedPairs strips2 := by unfold sortedPairs; decide

def modeICheckNode (s x : Face) : Bool :=
  let p := pricedCandidates strips1 (short3 g331 s (target k331 x))
  p.length==1 && p.all (fun r => (admissible1 s (target k331 x)).contains r)

def modeIICheckNode (s x : Face) : Bool :=
  let p := pricedCandidates strips2 (short3 g332 s (target k332 x))
  p.length==1 && p.all (fun r => (admissible2Node s x).contains r)

def modeICheckMark (s t : Face) : Bool :=
  let p := pricedCandidates strips1 (short3 g331 s [t])
  p.length==1 && p.all (fun r => (admissible1 s [t]).contains r)

theorem modeI_pricing_check_nodes :
    ([0,4,5].all fun s => (List.range 6).all (modeICheckNode s)) = true := by decide
theorem modeII_pricing_check_nodes :
    (mode2IDs.all fun s => (List.range 6).all (modeIICheckNode s)) = true := by decide
theorem modeI_pricing_check_marks :
    ([0,4,5].all fun s => [0,4,5].all (modeICheckMark s)) = true := by decide

theorem chosenModeIINode {s x : Face} (hs : s ∈ mode2IDs) (hx : x < 6) :
    ∃ p t, UniqueTo (mouth strips2) (price strips2.length Fin.val)
        (· ∈ target k332 x) s p t ∧
      rooms (mouth strips2) s p ∈ admissible2Node s x := by
  have hh : target k332 x ∈ rowGoals k332 mode2IDs := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩
  obtain ⟨p,t,ge,h⟩ := chosenModeII hs hh
  have hp := optimal_in_pricedCandidates modeII_bounded modeII_table
    modeII_nodup modeII_sorted ge ⟨_,h⟩
  have h' := List.all_eq_true.mp (List.all_eq_true.mp modeII_pricing_check_nodes s hs)
    x (List.mem_range.mpr hx)
  change (_ && _) = true at h'
  rw [Bool.and_eq_true] at h'
  exact ⟨p,t,ge, List.contains_iff_mem.mp (List.all_eq_true.mp h'.2 _ hp)⟩

end ConcreteDual

#print axioms ConcreteDual.chosenModeIINode

namespace ConcreteDual
open RouteGeodesic

theorem chosenModeINode {s x : Face} (hs : s ∈ [0,4,5]) (hx : x < 6) :
    ∃ p t, UniqueTo (mouth strips1) (price strips1.length Fin.val)
        (· ∈ target k331 x) s p t ∧
      rooms (mouth strips1) s p ∈ admissible1 s (target k331 x) := by
  have hh : target k331 x ∈ rowGoals k331 [0,4,5] := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩
  obtain ⟨p,t,ge,h⟩ := chosenModeI hs hh
  have hp := optimal_in_pricedCandidates modeI_bounded modeI_table
    modeI_nodup modeI_sorted ge ⟨_,h⟩
  have h' := List.all_eq_true.mp (List.all_eq_true.mp modeI_pricing_check_nodes s hs)
    x (List.mem_range.mpr hx)
  change (_ && _) = true at h'
  rw [Bool.and_eq_true] at h'
  exact ⟨p,t,ge, List.contains_iff_mem.mp (List.all_eq_true.mp h'.2 _ hp)⟩

theorem chosenModeIMark {s x : Face} (hs : s ∈ [0,4,5]) (hx : x ∈ [0,4,5]) :
    ∃ p t, UniqueTo (mouth strips1) (price strips1.length Fin.val)
        (· ∈ [x]) s p t ∧ rooms (mouth strips1) s p ∈ admissible1 s [x] := by
  have hh : [x] ∈ rowGoals k331 [0,4,5] := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨p,t,ge,h⟩ := chosenModeI hs hh
  have hp := optimal_in_pricedCandidates modeI_bounded modeI_table
    modeI_nodup modeI_sorted ge ⟨_,h⟩
  have h' := List.all_eq_true.mp (List.all_eq_true.mp modeI_pricing_check_marks s hs) x hx
  change (_ && _) = true at h'
  rw [Bool.and_eq_true] at h'
  exact ⟨p,t,ge, List.contains_iff_mem.mp (List.all_eq_true.mp h'.2 _ hp)⟩

theorem chosenModeIIMark {s x : Face} (hs : s ∈ mode2IDs) (hx : x ∈ mode2IDs) :
    ∃ p t, UniqueTo (mouth strips2) (price strips2.length Fin.val)
        (· ∈ [x]) s p t ∧ rooms (mouth strips2) s p ∈ short3 g332 s [x] := by
  have hh : [x] ∈ rowGoals k332 mode2IDs := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  exact chosenModeII hs hh

/-- Mode II's two far routes needed in E2/F2 come from the very same
common metric used for all mark and node cases. -/
theorem modeII_farRoutes :
    (∃ p t, UniqueTo (mouth strips2) (price strips2.length Fin.val)
      (· ∈ target k332 3) 0 p t ∧ rooms (mouth strips2) 0 p = [0,1]) ∧
    (∃ p t, UniqueTo (mouth strips2) (price strips2.length Fin.val)
      (· ∈ target k332 1) 2 p t ∧ rooms (mouth strips2) 2 p = [2,1]) := by
  constructor
  · obtain ⟨p,t,g,h⟩ := chosenModeIINode (s := 0) (x := 3) (by decide) (by decide)
    have hh : admissible2Node 0 3 = [[0,1]] := by decide
    rw [hh,List.mem_singleton] at h
    exact ⟨p,t,g,h⟩
  · obtain ⟨p,t,g,h⟩ := chosenModeIINode (s := 2) (x := 1) (by decide) (by decide)
    have hh : admissible2Node 2 1 = [[2,1]] := by decide
    rw [hh,List.mem_singleton] at h
    exact ⟨p,t,g,h⟩

end ConcreteDual

#print axioms ConcreteDual.chosenModeINode
#print axioms ConcreteDual.chosenModeIMark
#print axioms ConcreteDual.chosenModeIIMark
#print axioms ConcreteDual.modeII_farRoutes

end Kuratowski.RouteCatalogue
