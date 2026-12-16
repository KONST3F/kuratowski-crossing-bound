import Std

/-! Exact finite dual route and actual-chord certificate audit.
No topological drawing theorem or global crossing estimate is asserted in this file. -/
namespace Kuratowski.FiniteRoutes

abbrev Side := Nat
abbrev Face := Nat
abbrev Route := List Face
abbrev FaceCycles := List (List Nat)
abbrev Dual := List (List (Face × Side))

def side (u v : Nat) : Side := 16 * min u v + max u v

def atEnd (x : Nat) (e : Side) : Bool := x == e / 16 || x == e % 16

def ends (e : Side) : List Nat := [e / 16, e % 16]

def pairSteps {α : Type} : List α → List (α × α)
  | x :: y :: xs => (x,y) :: pairSteps (y :: xs)
  | _ => []

def boundary (vs : List Nat) : List Side :=
  (pairSteps (vs ++ [vs.headD 0])).map (fun (u,v) => side u v)

def dual (fs : FaceCycles) (lift : Side → Side) : Dual :=
  let boundaries := fs.map boundary
  boundaries.zipIdx |>.map fun (a,i) =>
    boundaries.zipIdx |>.filterMap fun (b,j) =>
      if i == j then none
      else (a.find? b.contains).map fun e => (j,lift e)

def neighbors (g : Dual) (i : Face) : List Face := (g[i]?.getD []).map Prod.fst

def routeLabels (g : Dual) (p : Route) : List Side :=
  (pairSteps p).map fun (a,b) =>
    (((g[a]?.getD []).find? (fun x => x.1 == b)).getD (0,0)).2

/-! The enumeration is exhaustive at a specified length. It does not merely
look in the route tables reproduced in the article. -/
def simpleFrom (g : Dual) : Nat → Face → List Route
  | 0, s => [[s]]
  | n+1, s => (neighbors g s).flatMap fun t =>
      (((simpleFrom g n t).filter fun p => !p.contains s).map (s :: ·))

inductive SimpleOf (g : Dual) : Nat → Face → Route → Prop where
  | base (s) : SimpleOf g 0 s [s]
  | step {n s t p} : t ∈ neighbors g s → s ∉ p → SimpleOf g n t p →
      SimpleOf g (n+1) s (s::p)

theorem mem_simpleFrom (g : Dual) (n s : Nat) (p : Route) :
    p ∈ simpleFrom g n s ↔ SimpleOf g n s p := by
  induction n generalizing s p with
  | zero =>
    constructor
    · simp [simpleFrom]
      intro h
      subst p
      exact .base s
    · intro h
      cases h
      simp [simpleFrom]
  | succ n ih =>
    constructor
    · intro h
      simp only [simpleFrom,List.mem_flatMap,List.mem_map,List.mem_filter] at h
      obtain ⟨t,ht,q,⟨hq,hn⟩,rfl⟩ := h
      exact .step ht (by simpa using hn) ((ih t q).mp hq)
    · intro h
      cases h with
      | @step _ _ t q ht hn hq =>
        simp only [simpleFrom,List.mem_flatMap,List.mem_map,List.mem_filter]
        exact ⟨t,ht,q,⟨(ih t q).mpr hq,by simpa using hn⟩,rfl⟩

def pathsAt (g : Dual) (s : Face) (goal : List Face) (n : Nat) : List Route :=
  (simpleFrom g n s).filter fun p => goal.contains (p.getLastD 0)

def short3 (g : Dual) (s : Face) (goal : List Face) : List Route :=
  let z := pathsAt g s goal 0
  let a := pathsAt g s goal 1
  let b := pathsAt g s goal 2
  if z.isEmpty then
    if a.isEmpty then
      if b.isEmpty then pathsAt g s goal 3 else b
    else a
  else z

theorem mem_short3_of_minimal {g : Dual} {s : Face} {goal : List Face}
    {n : Nat} {p : Route} (hn : n ≤ 3) (hp : p ∈ pathsAt g s goal n)
    (hmin : ∀ m < n, pathsAt g s goal m = []) :
    p ∈ short3 g s goal := by
  have hn' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  have nonempty {l : List Route} (h : p ∈ l) : l.isEmpty = false := by
    cases l with | nil => simp at h | cons q qs => rfl
  rcases hn' with rfl | rfl | rfl | rfl
  · simpa [short3,nonempty hp] using hp
  · simpa [short3,hmin 0 (by decide),nonempty hp] using hp
  · simpa [short3,hmin 0 (by decide),hmin 1 (by decide),nonempty hp] using hp
  · simpa [short3,hmin 0 (by decide),hmin 1 (by decide),hmin 2 (by decide)] using hp

def target (fs : FaceCycles) (x : Nat) : List Face :=
  fs.zipIdx.filterMap fun (vs,f) => if vs.contains x then some f else none

def liftDiagonals (a b : Nat) (e : Side) : Side :=
  if e == side 0 6 || e == side a 6 then side 0 a
  else if e == side 1 6 || e == side b 6 then side 1 b
  else e

def k5 : FaceCycles :=
  [[6,0,1],[6,1,2],[6,2,3],[6,3,0],[4,1,0],[4,2,1],[4,3,2],[4,0,3]]

def g5 : Dual := dual k5 (liftDiagonals 2 3)

def carriers5 : List (Side × Face) :=
  [(side 0 1,0),(side 0 2,0),(side 1 3,0),(side 2 3,2),
   (side 1 2,5),(side 1 4,5),(side 2 4,5),(side 0 3,7),(side 0 4,7),(side 3 4,7)]

def ids5 : List Face := [0,2,5,7]

def oldWeight5 (f x : Nat) : List Side :=
  if f==0 then
    if x==2 then [side 1 3] else if x==3 then [side 0 2] else if x==4 then [side 0 1] else []
  else if f==2 then
    if x==0 then [side 1 3] else if x==1 then [side 0 2] else if x==4 then [side 2 3] else []
  else if f==5 then
    if x==0 then [side 1 4] else if x==3 then [side 2 4] else []
  else
    if x==1 then [side 0 4] else if x==2 then [side 3 4] else []

def mid (a b : Side) (s t : Face) : Face :=
  let key := side s t
  if key == side 0 2 then 1
  else if key == side 0 5 then
    if a == side 1 2 || b == side 1 2 then 1 else 4
  else if key == side 0 7 then
    if a == side 0 3 || b == side 0 3 then 3 else 4
  else if key == side 5 7 then 4
  else 6

def shared (a b : Side) : List Nat := (ends a).filter (ends b).contains

def lostTogether (a b : Side) : List Side :=
  let ab := (ends a ++ ends b).eraseDups
  let other := (List.range 5).filter (fun x => !ab.contains x)
  let ends' := ab.filter (fun x => !(shared a b).contains x)
  match other, ends' with
  | [d,e], [u,v] => [side u v, side d e]
  | _, _ => []

def distinctTwo (l : List Side) : Bool := l.length == l.eraseDups.length

def k5PairCheck (i j : Side × Face) : Bool :=
  if i.2 == j.2 then true else
    let p := [i.2, mid i.1 j.1 i.2 j.2, j.2]
    let used := routeLabels g5 p
    (short3 g5 i.2 [j.2]).contains p && distinctTwo used
      && (if (shared i.1 j.1).isEmpty then true
          else (lostTogether i.1 j.1).length == 2 && used.all (fun e => !(lostTogether i.1 j.1).contains e))

def k5NodeCheck (i x : Nat) : Bool :=
  let p := short3 g5 i (target k5 x)
  let needed := oldWeight5 i x
  !p.isEmpty && p.length == 1
    && p.all (fun q => routeLabels g5 q == needed)
    && needed.all (fun e => !atEnd x e)
    && (carriers5.filter fun a => a.2 == i && !atEnd x a.1).all fun (a,_) =>
       match ends a, (List.range 5).filter (fun y => y != x && !atEnd y a) with
       | [u,v], [d,e] => needed.all fun f => f != side u x && f != side v x && f != side d e
       | _, _ => false

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem k5_J2 : (ids5.all fun i => (List.range 5).all (k5NodeCheck i)) = true := by decide
theorem k5_J3 : (carriers5.all fun a => carriers5.all (k5PairCheck a)) = true := by decide

/-! K3,3 face IDs: L=0, M=1, R=2, N/E/F=3/4/5 in mode I;
L/M/R=0/1/2, O0/O2/O4=3/4/5 and I0/I2/I4=6/7/8 in mode II. -/
def k331 : FaceCycles := [[0,6,1],[1,6,3,2],[3,6,4],[4,6,0,5],[2,3,4,5],[5,0,1,2]]

def k332 : FaceCycles :=
  [[0,6,1],[1,6,3,2],[3,6,4],[0,1,2],[2,3,4],[4,6,0],[0,2,5],[2,4,5],[4,0,5]]

def g331 : Dual := dual k331 (liftDiagonals 3 4)

def g332 : Dual := dual k332 (liftDiagonals 3 4)

def twoCheap (es : List Side) (p : Route) : Bool :=
  (pairSteps p).all fun (a,b) => es.contains (side a b)

def filterWhenSome {α : Type} (P : α → Bool) (paths : List α) : List α :=
  let better := paths.filter P
  if better.isEmpty then paths else better

def admissible1 (s : Face) (targetFaces : List Face) : List Route :=
  filterWhenSome (twoCheap [side 0 5,side 4 5]) (short3 g331 s targetFaces)

def node1Expect (s x : Nat) : List Side :=
  if s==5 && (x==3 || x==4) then [side 2 5]
  else if s==4 && (x==0 || x==1) then [side 2 5]
  else if s==0 && (x==2 || x==5) then [side 0 1]
  else if s==0 && x==3 then [side 1 4]
  else if s==0 && x==4 then [side 0 3]
  else []

def mode1Node (s x : Nat) : Bool :=
  let p := admissible1 s (target k331 x)
  let es := node1Expect s x
  p.length==1 && p.all (fun z => routeLabels g331 z==es) &&
    es.all (fun e => !atEnd x e)

def mode1Marks (s t : Nat) : Bool :=
  let ps := admissible1 s [t]
  !ps.isEmpty && ps.all fun p =>
    let es := routeLabels g331 p
    es.length≤2 && distinctTwo es
      && (if es.length==2 then side s t == side 0 4 && es.contains (side 0 1)
                                && es.contains (side 2 5) else true)

theorem k33_modeI_J4 : ([0,4,5].all fun s => (List.range 6).all (mode1Node s))=true := by decide

theorem k33_modeI_J5 : ([0,4,5].all fun s => [0,4,5].all (mode1Marks s))=true := by decide

def mode2IDs : List Face := [0,1,2,6,7]

def carriers2 : List (Nat × (Nat × Face)) :=
  [(0,1,0),(0,3,0),(2,1,1),(2,3,1),(4,1,2),(4,3,2),(0,5,6),(2,5,6),(4,5,7)]

def onFace (s : Face) : List (Nat×Nat) :=
  carriers2.filterMap fun (a,b,f) => if f==s then some (a,b) else none

def delta : List Side := [side 0 2,side 2 4,side 0 4]

def toOld (es : List Side) : List Side := es.filter fun e => !(delta.contains e)

def toChord (es : List Side) : List Side := es.filter delta.contains

def avoidHigh (p : Route) : Bool :=
  (pairSteps p).all fun (a,b) => side a b != side 6 7

def admissible2Node (s x : Nat) : List Route :=
  let ps := filterWhenSome avoidHigh (short3 g332 s (target k332 x))
  if (ps.headD []).length == 2 then
    filterWhenSome (twoCheap [side 0 1,side 1 2]) ps
  else ps

def tableJ7 (s x : Nat) : List (List Side × List Side) :=
  let z := [([],[])]
  if s==0 then
    if x==2 || x==3 then [([side 1 4],[])]
    else if x==4 then [([side 0 3],[])]
    else if x==5 then [([side 0 1],[side 0 2]),([side 0 3],[side 0 4])]
    else z
  else if s==2 then
    if x==1 || x==2 then [([side 0 3],[])]
    else if x==0 then [([side 1 4],[])]
    else if x==5 then [([side 3 4],[side 2 4]),([side 1 4],[side 0 4])]
    else z
  else if s==1 then
    if x==0 then [([side 1 4],[])]
    else if x==4 then [([side 0 3],[])]
    else if x==5 then [([side 1 2],[side 0 2]),([side 2 3],[side 2 4])]
    else z
  else if s==6 then
    if x==4 then [([side 2 5],[]),([side 0 5],[])]
    else if x==1 then [([],[side 0 2])]
    else if x==3 then [([side 1 2],[side 0 2])]
    else z
  else
    if x==0 then [([side 2 5],[]),([side 4 5],[])]
    else if x==3 then [([],[side 2 4])]
    else if x==1 then [([side 2 3],[side 2 4])]
    else z

def mode2Node (s x : Nat) : Bool :=
  let ps := admissible2Node s x
  !ps.isEmpty && ps.all fun p =>
    let es := routeLabels g332 p
    let os := toOld es
    let ch := toChord es
    (tableJ7 s x).contains (os,ch) &&
    os.length≤1 && ch.length≤1 && os.all (fun e => !atEnd x e)
      && ch.all (fun e => [1,3,5].contains x &&
                    (onFace s).all (fun (a,b) => x != b && atEnd a e))

/-- A pair of side identifiers needs width 128, unlike a single side. -/
def sidePair (a b : Side) : Nat := 128 * min a b + max a b

def tableJ8 (s t : Nat) : List Side :=
  let f := side s t
  if f == side 0 2 then [sidePair (side 1 4) (side 0 3)]
  else if f == side 6 2 then
    [sidePair (side 2 5) (side 3 4),sidePair (side 0 5) (side 1 4),sidePair (side 1 2) (side 0 3)]
  else if f == side 7 0 then
    [sidePair (side 2 5) (side 0 1),sidePair (side 4 5) (side 0 3),sidePair (side 2 3) (side 1 4)]
  else []

def mode2Marks (s t : Nat) : Bool :=
  let ps := short3 g332 s [t]
  !ps.isEmpty && ps.all fun p =>
    let es := routeLabels g332 p
    let os := toOld es
    let ch := toChord es
    os.length≤2 && distinctTwo os &&
      ch.length == (if (s≥6) == (t≥6) then 0 else 1) &&
      (match os with | [a,b] => (tableJ8 s t).contains (sidePair a b) | _ => true) &&
      ch.all (fun e => (onFace s).all fun (a,b) => (onFace t).all fun (c,d) =>
                     b != d && (atEnd a e || atEnd c e))

theorem k33_modeII_J7_J4 : (mode2IDs.all fun s => (List.range 6).all (mode2Node s))=true := by decide

theorem k33_modeII_J8_J5 : (mode2IDs.all fun s => mode2IDs.all (mode2Marks s))=true := by decide

/-- Finite dual part of the near/far-port argument. No pairwise arc
intersection assertion is built into these computations. -/
def farSector (near far own mirror : Nat) : Bool :=
  admissible2Node own far == [[own,1]] &&
  admissible2Node 1 near == [[1,own]] &&
  admissible2Node mirror near == [[mirror,5]] &&
  ([1,mirror,6,7].all fun s => (admissible2Node s far).all fun p => !p.contains own)

theorem far_sector_inputs : (farSector 0 3 0 2 && farSector 4 1 2 0) = true := by decide

def inner (p : List Nat) : List Nat := (p.drop 1).take (p.length-2)

def edgeList (p : List Nat) : List Side := (pairSteps p).map fun (a,b) => side a b

def noRepeats (p : List Nat) : Bool := p.length == p.eraseDups.length

def oldCompressed (c : Option Nat) : List Side :=
  (([0,2,4].flatMap fun a => [1,3,5].map fun b => side a b).filter fun e =>
    e != side 0 1 && (match c with | none => true | some x => e != side x 3))
    ++ [side 0 6,side 1 6] ++
    (match c with | none => [] | some x => [side x 7,side 3 7])

def verifyWitness (targetKind : Option Nat) (v : List Nat) (w : List (List Nat)) : Bool :=
  let pp := v.take 3 |>.flatMap fun a => (v.drop 3).map fun b => (a,b)
  let ip := w.flatMap inner
  let es := w.flatMap edgeList
  let external := es.filter fun e => !(oldCompressed targetKind).contains e
  v.length==6 && noRepeats v && w.length==9 && noRepeats ip
    && noRepeats es && ip.all (fun j => !v.contains j)
    && (w.zip pp).all (fun (p,a,b) => p.length≥2 && noRepeats p && p.headD 8==a && p.getLastD 8==b)
    && external.length == 2 && external.contains (side 0 2)
    && external.contains (side 6 (if targetKind.isNone then 3 else 7))

theorem chord_to_node_actual :
  verifyWitness none [6,2,4,1,3,0]
    [[6,1],[6,3],[6,0],[2,1],[2,3],[2,0],[4,1],[4,3],[4,5,0]] = true := by decide

theorem chord_same_carrier_actual :
  verifyWitness (some 0) [7,2,4,1,3,0]
    [[7,6,1],[7,3],[7,0],[2,1],[2,3],[2,0],[4,1],[4,3],[4,5,0]] = true := by decide

theorem chord_other_carrier_at_endpoint_actual :
  verifyWitness (some 2) [6,2,4,1,7,0]
    [[6,1],[6,7],[6,0],[2,1],[2,7],[2,0],[4,1],[4,3,7],[4,5,0]] = true := by decide

theorem chord_other_carrier_away_actual :
  verifyWitness (some 4) [6,2,4,1,7,0]
    [[6,1],[6,7],[6,0],[2,1],[2,3,7],[2,0],[4,1],[4,7],[4,5,0]] = true := by decide

end Kuratowski.FiniteRoutes
