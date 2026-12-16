import Kuratowski.MarkedTable

/-! Payment of a complete old-edge itinerary from the two terminal
sites and actual physical edge choices. -/
namespace Kuratowski.OnePart
open Classical CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind}
variable {X : Subdivision k.graph G} {x y : V} {T : Finset E}

def Lives (X : Subdivision k.graph G) (x : V) : Site k → Prop
  | .inl a => X.branch a = x
  | .inr i => (X.wire i).Interior x

theorem Lives.unique {a b : Site k} (h : Lives X x a) (g : Lives X x b) : a=b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (X.branch.injective (h.trans g.symm))
    | inr j => exact (branch_not_mark X ⟨a,h⟩ ⟨j,g⟩).elim
  | inr i =>
    cases b with
    | inl b => exact (branch_not_mark X ⟨b,g⟩ ⟨i,h⟩).elim
    | inr j => exact congrArg Sum.inr (mark_unique_carrier X h g)

theorem site_exists (X : Subdivision k.graph G) (x : On X) : ∃ t, Lives X x.val t := by
  rcases (on_iff_branch_or_mark X x.val).mp x.property with ⟨b,hb⟩|⟨j,hj⟩
  · exact ⟨.inl b,hb⟩
  · exact ⟨.inr j,hj⟩

def site (X : Subdivision k.graph G) (x : On X) : Site k := (site_exists X x).choose
theorem lives (X : Subdivision k.graph G) (x : On X) : Lives X x.val (site X x) :=
  (site_exists X x).choose_spec

def Exceptional : {k : Kind} → Subdivision k.graph G → Finset E → Prop
  | .K5, _, _ => False
  | .K33, D, T => Six.sameColour D T

/-- Each paid witness has the exact given trace T. -/
def Settles (G : Graph V E) (core T : Finset E) : List E → Prop
  | [] => Keeps G core T ∅
  | [e] => Keeps G core T {e}
  | [e,f] => KeepsTwo G core T e f
  | _ => False

structure Physical (X : Subdivision k.graph G) where
  atWire : k.Edge → E
  onWire : ∀ i, atWire i ∈ (X.wire i).edges

theorem Physical.one (B : Physical X) {l : List k.Edge} (limit : l.length ≤ 1)
    (plain : Keeps G X.edges T ∅)
    (one : ∀ i ∈ l, Keeps G X.edges T {B.atWire i}) :
    Settles G X.edges T (l.map B.atWire) := by
  rcases l with _|⟨i,_|⟨j,r⟩⟩
  · exact plain
  · exact one i (by simp)
  · simp at limit

theorem Physical.two (B : Physical X) {l : List k.Edge} (limit : l.length ≤ 2) (nd : l.Nodup)
    {ok : k.Edge → Prop} (opts : Offers X T ok) (ha : ∀ i ∈ l, ok i) :
    Settles G X.edges T (l.map B.atWire) := by
  rcases l with _|⟨i,_|⟨j,_|⟨q,r⟩⟩⟩
  · exact opts.plain
  · exact opts.one (ha i (by simp)) (B.onWire i)
  · exact opts.two (ha i (by simp)) (ha j (by simp))
      (fun h => (List.nodup_cons.mp nd).1 (by simp [h])) (B.onWire i) (B.onWire j)
  · simp at limit

def Physical.pay (B : Physical X) (M : Mode k) (s t : Site k) : List E :=
  (M.old s t).map B.atWire

theorem Physical.plain (B : Physical X) {M : Mode k} {s t : Site k}
    (h : M.old s t = []) (p : Keeps G X.edges T ∅) :
    Settles G X.edges T (B.pay M s t) := by
  rw [pay,h]
  exact p

theorem Five.pay {D : Subdivision Kind.K5.graph G} (B : Physical D)
    {s t : Site .K5} (h : Link D x y T) (hs : Lives D x s) (ht : Lives D y t)
    (hv : Mode.cube.valid s t) : Settles G D.edges T (B.pay .cube s t) := by
  cases s with
  | inl a =>
    change D.branch a = x at hs
    subst x
    cases t with
    | inl b =>
      change D.branch b = y at ht
      subst y
      obtain ⟨lim,inc,_⟩ := Mode.cubeNodes a b
      obtain ⟨h0,h1⟩ := Five.nodes h
      exact B.one lim h0 (fun i hi => h1 (inc i hi) (B.onWire i))
    | inr _ => exact False.elim hv
  | inr i =>
    cases t with
    | inl b =>
      change D.branch b = y at ht
      subst y
      obtain ⟨lim,ok,_⟩ := Mode.cubeHead i b
      obtain ⟨h0,h1⟩ := Five.any_head (i:=i) hs h.symm
      exact B.one lim h0 (fun j hj => h1 (ok j hj) (B.onWire j))
    | inr j =>
      obtain ⟨lim,nd,loc,ok,_⟩ := Mode.cubeMarks i j
      by_cases e : i=j
      · subst j
        exact B.plain (loc rfl) (h.simple_payment (OnWire.interior (j:=i) hs)
          (OnWire.interior (j:=i) ht)).1
      exact B.two lim nd (Five.any_marks e hs ht h) ok

theorem Six.pay {D : Subdivision Kind.K33.graph G} (B : Physical D) (M : Mode .K33)
    {s t : Site .K33} (h : Link D x y T) (hs : Lives D x s) (ht : Lives D y t)
    (hv : M.valid s t) (hn : ¬Six.sameColour D T) :
    Settles G D.edges T (B.pay M s t) := by
  cases s with
  | inl a =>
    change D.branch a = x at hs
    subst x
    cases t with
    | inl b =>
      change D.branch b = y at ht
      subst y
      obtain ⟨lim,inc⟩ := Mode.sixNodes M a b
      have ex : ∃ i, Kind.K33.graph.Joins i a b := by
        cases a with
        | inl a =>
          cases b with
          | inl b => exact (hn ⟨a,b,.inl h⟩).elim
          | inr b => exact ⟨(a,b),.inl rfl⟩
        | inr a =>
          cases b with
          | inl b => exact ⟨(b,a),.inr rfl⟩
          | inr b => exact (hn ⟨a,b,.inr h⟩).elim
      obtain ⟨i,hi⟩ := ex
      obtain ⟨h0,h1⟩ := Six.opposite hi h
      exact B.one lim h0 (fun i hi => h1 (inc i hi) (B.onWire i))
    | inr _ => cases M <;> exact False.elim hv
  | inr i =>
    cases t with
    | inl b =>
      change D.branch b = y at ht
      subst y
      obtain ⟨lim,ok⟩ := Mode.sixHead M i b
      obtain ⟨h0,h1⟩ := Six.any_head (i:=i) hs h.symm
      exact B.one lim h0 (fun j hj => h1 (ok j hj) (B.onWire j))
    | inr j =>
      obtain ⟨lim,nd,loc⟩ := Mode.sixMarks M i j
      by_cases e : i=j
      · subst j
        exact B.plain (loc rfl) (h.simple_payment (OnWire.interior (j:=i) hs)
          (OnWire.interior (j:=i) ht)).1
      exact B.two lim nd (Six.any_marks e hs ht h) (fun _ _ => trivial)

theorem physical_payment (B : Physical X) (M : Mode k) (s t : On X)
    (h : Link X s.val t.val T) (hv : M.valid (site X s) (site X t)) (hn : ¬Exceptional X T) :
    Settles G X.edges T (B.pay M (site X s) (site X t)) := by
  cases k
  · cases M
    exact Five.pay B h (lives X s) (lives X t) hv
  · exact Six.pay B M h (lives X s) (lives X t) hv hn

theorem plain_payment (s t : On X) (h : Link X s.val t.val T) (hn : ¬Exceptional X T) :
    Settles G X.edges T [] := by
  cases k
  · exact Five.basic h s.property t.property
  · exact Six.basic h s.property t.property hn

#print axioms physical_payment
#print axioms plain_payment
end
end Kuratowski.OnePart
