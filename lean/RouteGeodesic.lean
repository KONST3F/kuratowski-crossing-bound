import Std

/-! Positive shortest routes in an undirected strip network. A route is a list of
actual strip identifiers and traversal sides; parallel strips retain their identities. -/
namespace Kuratowski.RouteGeodesic

variable {V E : Type}

abbrev Word (E : Type) := List (E × Bool)

def turn (e : E × Bool) : E × Bool := (e.1,!e.2)

def mirrored (p : Word E) : Word E := (p.map turn).reverse

@[simp] theorem turn_turn (e : E × Bool) : turn (turn e) = e := by
  rcases e with ⟨e,b⟩
  cases b <;> rfl

@[simp] theorem mirrored_append (p q : Word E) :
    mirrored (p ++ q) = mirrored q ++ mirrored p := by simp [mirrored]

@[simp] theorem mirrored_mirrored (p : Word E) : mirrored (mirrored p) = p := by
  simp [mirrored, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem mirrored_nil : mirrored ([] : Word E) = [] := rfl
@[simp] theorem mirrored_single (e : E × Bool) : mirrored [e] = [turn e] := rfl

/-- Each physical strip joins its two labelled mouths. -/
inductive Traverses (R : E → Bool → V) : V → Word E → V → Prop
  | nil (s) : Traverses R s [] s
  | cons (e b) {p t} : Traverses R (R e (!b)) p t →
      Traverses R (R e b) ((e,b)::p) t

variable {R : E → Bool → V}

def rooms (R : E → Bool → V) (s : V) (p : Word E) : List V :=
  s :: p.map (fun d => R d.1 (!d.2))

def cost (w : E → Nat) (p : Word E) : Nat := (p.map (w ∘ Prod.fst)).sum

@[simp] theorem cost_nil (w : E → Nat) : cost w [] = 0 := rfl

@[simp] theorem cost_cons (w : E → Nat) (d : E × Bool) (p : Word E) :
    cost w (d::p) = w d.1 + cost w p := rfl
@[simp] theorem cost_append (w : E → Nat) (p q : Word E) :
    cost w (p++q) = cost w p + cost w q := by simp [cost,List.sum_append]
@[simp] theorem cost_mirrored (w : E → Nat) (p : Word E) :
    cost w (mirrored p) = cost w p := by simp [cost, mirrored, List.map_reverse, List.map_map, Function.comp_def, turn]

theorem Traverses.append {s t u : V} {p q : Word E}
    (h : Traverses R s p t) (k : Traverses R t q u) :
    Traverses R s (p++q) u := by
  induction h with
  | nil => exact k
  | cons e b _ ih => exact .cons e b (ih k)

theorem Traverses.split {s t : V} {p q : Word E} (h : Traverses R s (p++q) t) :
    ∃ x, Traverses R s p x ∧ Traverses R x q t := by
  induction p generalizing s with
  | nil => exact ⟨s,.nil s,h⟩
  | cons d p ih =>
    cases h with
    | cons e b h =>
      obtain ⟨x,hp,hq⟩ := ih h
      exact ⟨x,.cons e b hp,hq⟩

theorem Traverses.single (e : E) (b : Bool) : Traverses R (R e b) [(e,b)] (R e (!b)) :=
  .cons e b (.nil _)

theorem Traverses.reverse {s t : V} {p : Word E} (h : Traverses R s p t) :
    Traverses R t (mirrored p) s := by
  induction h with
  | nil => exact .nil _
  | cons e b _ ih =>
    have h := ih.append (Traverses.single (R := R) e (!b))
    simpa [mirrored,turn] using h

theorem Traverses.end_unique {s t t' : V} {p : Word E}
    (h : Traverses R s p t) (h' : Traverses R s p t') : t = t' := by
  induction p generalizing s with
  | nil => cases h; cases h'; rfl
  | cons d p ih =>
    have tail {s t : V} (h : Traverses R s (d::p) t) :
        Traverses R (R d.1 (!d.2)) p t := by cases h; assumption
    exact ih (tail h) (tail h')

theorem rooms_cons (R : E → Bool → V) (s : V) (e : E) (b : Bool) (p : Word E) :
    rooms R s ((e,b)::p) = s :: rooms R (R e (!b)) p := rfl

theorem Traverses.rooms_append {s t u : V} {p q : Word E}
    (h : Traverses R s p t) (_k : Traverses R t q u) :
    rooms R s (p++q) = (rooms R s p).dropLast ++ rooms R t q := by
  induction h with
  | nil => rfl
  | cons e b _ ih =>
    rw [List.cons_append, rooms_cons, rooms_cons]
    simp only [rooms, List.dropLast_cons_cons, List.cons_append, List.cons.injEq, true_and] at *
    exact ih _k

theorem Traverses.mem_rooms_append {s t u x : V} {p q : Word E}
    (h : Traverses R s p t) (k : Traverses R t q u) :
    x ∈ rooms R s (p++q) ↔ x ∈ rooms R s p ∨ x ∈ rooms R t q := by
  induction h with
  | nil => simp [rooms]
  | cons e b _ ih => rw [List.cons_append, rooms_cons, rooms_cons, List.mem_cons, List.mem_cons, ih k, or_assoc]

theorem Traverses.start_mem {s t : V} {p : Word E} (_h : Traverses R s p t) :
    s ∈ rooms R s p := List.mem_cons_self

theorem Traverses.end_mem {s t : V} {p : Word E} (h : Traverses R s p t) :
    t ∈ rooms R s p := by
  induction h with
  | nil => exact List.mem_cons_self
  | cons e b _ ih => exact List.mem_cons_of_mem _ ih

theorem Traverses.split_vertex {s t x : V} {p : Word E} (h : Traverses R s p t)
    (hx : x ∈ rooms R s p) :
    ∃ a b, p = a++b ∧ Traverses R s a x ∧ Traverses R x b t := by
  induction h with
  | nil =>
    simp [rooms] at hx
    subst x
    exact ⟨[],[],rfl,.nil _,.nil _⟩
  | cons e b h ih =>
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact ⟨[],_,rfl,.nil _,.cons _ _ h⟩
    · obtain ⟨a,c,rfl,ha,hc⟩ := ih hx
      exact ⟨(e,b)::a,c,rfl,.cons _ _ ha,hc⟩

theorem Traverses.mem_rooms_reverse {s t x : V} {p : Word E} (h : Traverses R s p t) :
    x ∈ rooms R t (mirrored p) ↔ x ∈ rooms R s p := by
  constructor
  · intro hx
    obtain ⟨a,b,he,ha,hb⟩ := h.reverse.split_vertex hx
    have pe : p = mirrored b ++ mirrored a := by
      simpa using congrArg mirrored he
    rw [pe, hb.reverse.mem_rooms_append ha.reverse]
    exact .inl hb.reverse.end_mem
  · intro hx
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split_vertex hx
    rw [mirrored_append, hb.reverse.mem_rooms_append ha.reverse]
    exact .inl hb.reverse.end_mem

/-- Optimization over walks to a set of terminal rooms, not merely those in a
finite lookup list. The final room and the entire word are part of uniqueness. -/
structure UniqueTo (R : E → Bool → V) (w : E → Nat)
    (T : V → Prop) (s : V) (p : Word E) (t : V) : Prop where
  walk : Traverses R s p t
  final : T t
  optimal : ∀ {q u}, Traverses R s q u → T u → cost w p ≤ cost w q
  unique : ∀ {q u}, Traverses R s q u → T u → cost w p = cost w q → p = q

abbrev UniqueBetween (R : E → Bool → V) (w : E → Nat)
    (s : V) (p : Word E) (t : V) := UniqueTo R w (· = t) s p t

theorem UniqueTo.suffix {w : E → Nat} {T : V → Prop} {s x t : V} {a b : Word E}
    (ge : UniqueTo R w T s (a++b) t) (ha : Traverses R s a x)
    (hb : Traverses R x b t) : UniqueTo R w T x b t := by
  refine ⟨hb,ge.final,?_,?_⟩
  · intro q u hq hu
    have h := ge.optimal (ha.append hq) hu
    simp only [cost_append] at h
    omega
  · intro q u hq hu he
    have h := ge.unique (ha.append hq) hu (by simp [he])
    exact List.append_cancel_left h

theorem UniqueTo.factor {w : E → Nat} {T : V → Prop} {s x y t : V}
    {a b c : Word E} (ge : UniqueTo R w T s (a++b++c) t)
    (ha : Traverses R s a x) (hb : Traverses R x b y) (hc : Traverses R y c t) :
    UniqueBetween R w x b y := by
  refine ⟨hb,rfl,?_,?_⟩
  · intro q u hq hu
    subst u
    have h := ge.optimal ((ha.append hq).append hc) ge.final
    simp only [cost_append] at h
    omega
  · intro q u hq hu he
    subst u
    have h := ge.unique ((ha.append hq).append hc) ge.final (by simp [he])
    exact List.append_cancel_left (List.append_cancel_right h)

theorem UniqueBetween.reverse {w : E → Nat} {s t : V} {p : Word E}
    (ge : UniqueBetween R w s p t) : UniqueBetween R w t (mirrored p) s := by
  refine ⟨ge.walk.reverse,rfl,?_,?_⟩
  · intro q u hq hu
    subst u
    simpa using ge.optimal hq.reverse rfl
  · intro q u hq hu he
    subst u
    have h := ge.unique hq.reverse rfl (by simpa using he)
    simpa using congrArg mirrored h

theorem UniqueTo.agree {w : E → Nat} {T : V → Prop} {s t u : V} {p q : Word E}
    (hp : UniqueTo R w T s p t) (hq : UniqueTo R w T s q u) : p = q ∧ t = u := by
  have he := hp.unique hq.walk hq.final
    (Nat.le_antisymm (hp.optimal hq.walk hq.final) (hq.optimal hp.walk hp.final))
  exact ⟨he,hp.walk.end_unique (he ▸ hq.walk)⟩


theorem rooms_append_tail (R : E → Bool → V) (s t : V) (p q : Word E) :
    rooms R s (p++q) = rooms R s p ++ (rooms R t q).tail := by
  simp [rooms]

theorem Traverses.rooms_reverse {s t : V} {p : Word E} (h : Traverses R s p t) :
    rooms R t (mirrored p) = (rooms R s p).reverse := by
  induction h with
  | nil => rfl
  | @cons e b p t _ ih =>
    rw [show (e,b)::p = [(e,b)] ++ p from rfl, mirrored_append, mirrored_single,
      rooms_append_tail R _ (R e (!b)), ih]
    simp [rooms,turn]

theorem Traverses.rooms_last {s t : V} {p : Word E} (h : Traverses R s p t) :
    rooms R s p = (rooms R s p).dropLast ++ [t] := by
  simpa [rooms] using h.rooms_append (Traverses.nil (R := R) t)

/-- Splitting at two visited rooms in one of their two possible orders. -/
theorem Traverses.factor_between {s t x y : V} {p : Word E}
    (h : Traverses R s p t) (hx : x ∈ rooms R s p) (hy : y ∈ rooms R s p) :
    (∃ a b c, p = a++b++c ∧ Traverses R s a x ∧ Traverses R x b y ∧
      Traverses R y c t) ∨
    (∃ a b c, p = a++b++c ∧ Traverses R s a y ∧ Traverses R y b x ∧
      Traverses R x c t) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split_vertex hx
  rcases (ha.mem_rooms_append hb).mp hy with hy | hy
  · obtain ⟨i,j,rfl,hi,hj⟩ := ha.split_vertex hy
    exact .inr ⟨i,j,b,rfl,hi,hj,hb⟩
  · obtain ⟨i,j,rfl,hi,hj⟩ := hb.split_vertex hy
    exact .inl ⟨a,i,j,by simp [List.append_assoc],ha,hi,hj⟩

/-- Two optimal routes use the very same physical strips between any two
common rooms, up to reversing their direction. -/
theorem UniqueTo.common_factor {w : E → Nat} {T U : V → Prop}
    {s x y t S Z : V} {a b c q : Word E}
    (gp : UniqueTo R w T s (a++b++c) t) (gq : UniqueTo R w U S q Z)
    (ha : Traverses R s a x) (hb : Traverses R x b y) (hc : Traverses R y c t)
    (hx : x ∈ rooms R S q) (hy : y ∈ rooms R S q) :
    (∃ a' c', q = a'++b++c' ∧ Traverses R S a' x ∧ Traverses R y c' Z) ∨
    (∃ a' c', q = a'++mirrored b++c' ∧ Traverses R S a' y ∧ Traverses R x c' Z) := by
  have gb := gp.factor ha hb hc
  rcases gq.walk.factor_between hx hy with ⟨a',b',c',rfl,ha',hb',hc'⟩ |
    ⟨a',b',c',rfl,ha',hb',hc'⟩
  · have eq := (gb.agree (gq.factor ha' hb' hc')).1
    exact .inl ⟨a',c',by rw [eq],ha',hc'⟩
  · have eq := (gb.reverse.agree (gq.factor ha' hb' hc')).1
    exact .inr ⟨a',c',by rw [eq],ha',hc'⟩

/-- Locate the first vertex of a word in a set. No simplicity or optimality
hypothesis is needed for this purely combinatorial operation. -/
theorem Traverses.first_hit {s t : V} {p : Word E} (h : Traverses R s p t)
    {A : V → Prop} (someHit : ∃ z ∈ rooms R s p, A z) :
    ∃ x a b, p = a++b ∧ Traverses R s a x ∧ Traverses R x b t ∧ A x ∧
      ∀ z ∈ (rooms R s a).dropLast, ¬ A z := by
  classical
  induction h with
  | nil s =>
    obtain ⟨z,hz,hz'⟩ := someHit
    simp [rooms] at hz
    subst z
    exact ⟨s,[],[],rfl,.nil s,.nil s,hz',by simp [rooms]⟩
  | @cons e b p t h ih =>
    by_cases hA : A (R e b)
    · exact ⟨_,[],_,rfl,.nil _,.cons _ _ h,hA,by simp [rooms]⟩
    · have htail : ∃ z ∈ rooms R (R e (!b)) p, A z := by
        obtain ⟨z,hz,hz'⟩ := someHit
        rcases List.mem_cons.mp hz with he|hk
        · exact False.elim (hA (he ▸ hz'))
        · exact ⟨z,hk,hz'⟩
      obtain ⟨x,a,c,rfl,ha,hc,hx,hno⟩ := ih htail
      refine ⟨x,(e,b)::a,c,rfl,.cons _ _ ha,hc,hx,?_⟩
      intro z hz
      rw [rooms_cons] at hz
      simp only [rooms,List.dropLast_cons_cons,List.mem_cons] at hz
      rcases hz with he | hk
      · exact he ▸ hA
      · exact hno z hk

/-- If the routes meet at all, their entire intersection has the vertex set
of a single contiguous subword. Conversely every vertex of this subword is
on both routes, and both routes traverse those exact strips. -/
theorem UniqueTo.common_chain {w : E → Nat} {T U : V → Prop}
    {s t S Z : V} {p q : Word E}
    (gp : UniqueTo R w T s p t) (gq : UniqueTo R w U S q Z)
    (meet : ∃ z ∈ rooms R s p, z ∈ rooms R S q) :
    ∃ x y a b c, p = a++b++c ∧ Traverses R s a x ∧ Traverses R x b y ∧
      Traverses R y c t ∧
      ((∃ a' c', q = a'++b++c' ∧ Traverses R S a' x ∧ Traverses R y c' Z) ∨
      (∃ a' c', q = a'++mirrored b++c' ∧ Traverses R S a' y ∧ Traverses R x c' Z)) ∧
      (∀ z, z ∈ rooms R s p ∧ z ∈ rooms R S q ↔ z ∈ rooms R x b) := by
  obtain ⟨x,a,p',rfl,ha,hp',hx,hle⟩ := gp.walk.first_hit meet
  have meet' : ∃ z ∈ rooms R t (mirrored p'), z ∈ rooms R S q :=
    ⟨x,hp'.mem_rooms_reverse.mpr hp'.start_mem,hx⟩
  obtain ⟨y,c',b',hfac,hc',hb',hy,hri⟩ := hp'.reverse.first_hit meet'
  have eq : p' = mirrored b' ++ mirrored c' := by
    simpa using congrArg mirrored hfac
  let b := mirrored b'
  let c := mirrored c'
  have hp : a++p' = a++b++c := by rw [eq]; exact (List.append_assoc _ _ _).symm
  have hb : Traverses R x b y := hb'.reverse
  have hc : Traverses R y c t := hc'.reverse
  have gp' : UniqueTo R w T s (a++b++c) t := hp ▸ gp
  have hq := gp'.common_factor gq ha hb hc hx hy
  refine ⟨x,y,a,b,c,hp,ha,hb,hc,hq,?_⟩
  intro z
  constructor
  · intro ⟨hz,hqz⟩
    rw [hp,(ha.append hb).mem_rooms_append hc,ha.mem_rooms_append hb] at hz
    rcases hz with (hz | hz) | hz
    · rw [ha.rooms_last,List.mem_append,List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact False.elim (hle z hz hqz)
      · exact hb.start_mem
    · exact hz
    · have hr : z ∈ rooms R t c' := hc'.mem_rooms_reverse.mp hz
      rw [hc'.rooms_last,List.mem_append,List.mem_singleton] at hr
      rcases hr with hz | rfl
      · exact False.elim (hri z hz hqz)
      · exact hb.end_mem
  · intro hz
    refine ⟨?_,?_⟩
    · rw [hp,(ha.append hb).mem_rooms_append hc,ha.mem_rooms_append hb]
      exact .inl (.inr hz)
    · rcases hq with ⟨a',c',eq',ha',hc'⟩ | ⟨a',c',eq',ha',hc'⟩
      · rw [eq',(ha'.append hb).mem_rooms_append hc',ha'.mem_rooms_append hb]
        exact .inl (.inr hz)
      · rw [eq',(ha'.append hb.reverse).mem_rooms_append hc',ha'.mem_rooms_append hb.reverse]
        exact .inl (.inr (hb.mem_rooms_reverse.mpr hz))

def Simple (R : E → Bool → V) (s : V) (p : Word E) : Prop :=
  (rooms R s p).Nodup

def stripIds (p : Word E) : List E := p.map Prod.fst

theorem Traverses.cost_pos {w : E → Nat} {s t : V} {p : Word E}
    (_h : Traverses R s p t) (positive : ∀ i, 0 < w i) (nonempty : p ≠ []) :
    0 < cost w p := by
  cases p with
  | nil => exact False.elim (nonempty rfl)
  | cons d p => have z := positive d.1; simp only [cost_cons]; omega

/-- A positive shortest route cannot revisit a room, since a loop can be deleted. -/
theorem Traverses.simple_of_optimal {w : E → Nat} {s t : V} {p : Word E}
    (h : Traverses R s p t) (positive : ∀ i, 0 < w i)
    (optimal : ∀ q, Traverses R s q t → cost w p ≤ cost w q) :
    Simple R s p := by
  induction h with
  | nil => simp [Simple,rooms]
  | @cons e b p t h ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro hz
      obtain ⟨a,c,rfl,ha,hc⟩ := h.split_vertex hz
      have hh := optimal c hc
      have hp := positive e
      simp only [cost_cons,cost_append] at hh
      omega
    · intro q hq
      have h := optimal _ (Traverses.cons e b hq)
      simp only [cost_cons] at h
      omega

theorem Traverses.mouth_in_rooms {s t : V} {p : Word E} (h : Traverses R s p t)
    {e : E} (hm : e ∈ stripIds p) (b : Bool) : R e b ∈ rooms R s p := by
  induction h with
  | nil => simp [stripIds] at hm
  | cons i c _ ih =>
    rcases List.mem_cons.mp hm with hm | hm
    · subst e
      cases c <;> cases b <;> simp [rooms]
    · exact List.mem_cons_of_mem _ (ih hm)

theorem Traverses.nodup_strips {s t : V} {p : Word E} (h : Traverses R s p t)
    (hp : Simple R s p) : (stripIds p).Nodup := by
  induction h with
  | nil => simp [stripIds]
  | cons e b h ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp hp).2⟩
    intro he
    exact (List.nodup_cons.mp hp).1 (h.mouth_in_rooms he b)

theorem Traverses.parts {e : E} {b : Bool} {p : Word E} {s t : V}
    (h : Traverses R s ((e,b)::p) t) :
    s = R e b ∧ Traverses R (R e (!b)) p t := by
  cases h
  exact ⟨rfl,by assumption⟩

/-- The support of physical strips determines a simple route from a fixed
start, even when parallel strips connect the same pair of rooms. -/
theorem Traverses.eq_of_support {s t u : V} {p q : Word E}
    (h : Traverses R s p t) (g : Traverses R s q u)
    (hs : ∀ e, R e false ≠ R e true)
    (hp : Simple R s p) (hq : Simple R s q)
    (he : ∀ i, i ∈ stripIds p ↔ i ∈ stripIds q) : p = q := by
  induction p generalizing q s with
  | nil =>
    cases q with
    | nil => rfl
    | cons d q =>
      have bad := (he d.1).mpr List.mem_cons_self
      simp [stripIds] at bad
  | cons d p ih =>
    cases q with
    | nil =>
      have bad := (he d.1).mp List.mem_cons_self
      simp [stripIds] at bad
    | cons f q =>
      rcases d with ⟨e,b⟩
      rcases f with ⟨j,c⟩
      obtain ⟨sh,ht⟩ := h.parts
      obtain ⟨sj,gt⟩ := g.parts
      have same : e = j := by
        rcases List.mem_cons.mp ((he e).mp List.mem_cons_self) with hh | hh
        · exact hh
        · exact False.elim ((List.nodup_cons.mp hq).1 (sh.symm ▸ gt.mouth_in_rooms hh b))
      subst j
      have sameSide : b = c := by
        have hbc : R e b = R e c := sh.symm.trans sj
        cases b <;> cases c
        · rfl
        · exact False.elim (hs e hbc)
        · exact False.elim (hs e hbc.symm)
        · rfl
      subst c
      have hsub : ∀ i, i ∈ stripIds p ↔ i ∈ stripIds q := by
        intro i
        by_cases ie : i = e
        · subst i
          exact iff_of_false (List.nodup_cons.mp (h.nodup_strips hp)).1
            (List.nodup_cons.mp (g.nodup_strips hq)).1
        · have hh := he i
          simpa [stripIds,ie] using hh
      have e' := ih ht gt (List.nodup_cons.mp hp).2 (List.nodup_cons.mp hq).2 hsub
      rw [e']

private theorem sum_pow_bit_of_decreasing {l : List Nat}
    (h : l.Pairwise (· > ·)) (i : Nat) :
    (l.map (fun k => 2^k)).sum.testBit i = true ↔ i ∈ l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have h' := List.pairwise_cons.mp h
    let x := (l.map (fun k => 2^k)).sum
    have hx : x < 2^a := by
      by_cases hx : x < 2^a
      · exact hx
      · obtain ⟨j,hj,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_gt hx)
        have := h'.1 j ((ih h'.2 j).mp hbit)
        omega
    change (2^a+x).testBit i = true ↔ _
    rw [Nat.add_comm,← Nat.or_two_pow_eq_add_of_lt hx, Nat.testBit_or,
      Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih h'.2 i]
    simp [eq_comm,or_comm]


private theorem perm_sum_nat {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem sum_pow_bit {l : List Nat} (h : l.Nodup) (i : Nat) :
    (l.map (fun k => 2^k)).sum.testBit i = true ↔ i ∈ l := by
  let dl (a b : Nat) := decide (b ≤ a)
  let d := l.mergeSort dl
  have hp : d.Perm l := List.mergeSort_perm _ _
  have hn := List.nodup_iff_pairwise_ne.mp (hp.nodup_iff.mpr h)
  have hl : d.Pairwise (fun a b => b ≤ a) := by
    have hh := List.pairwise_mergeSort (le := dl)
      (by intro a b c; simp [dl]; omega)
      (by intro a b; simp [dl]; omega) l
    exact hh.imp (by intro a b; simp [dl])
  have hd : d.Pairwise (· > ·) := hl.imp₂ (by intro a b; omega) hn
  rw [← perm_sum_nat (hp.map (fun k => 2^k)),sum_pow_bit_of_decreasing hd i]
  exact hp.mem_iff

theorem Traverses.rank_nodup {s t : V} {p : Word E} (h : Traverses R s p t)
    (hs : Simple R s p) {rank : E → Nat} (inj : Function.Injective rank) :
    ((stripIds p).map rank).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (h.nodup_strips hs)).imp
    (by intro a b ne eq; exact ne (inj eq))

/-- All edge prices use the same primary unit, plus separate binary bits. -/
def price (k : Nat) (rank : E → Nat) (e : E) : Nat := 2^k + 2^(rank e)

def secondary (rank : E → Nat) (p : Word E) : Nat :=
  ((stripIds p).map (fun e => 2^(rank e))).sum

theorem cost_price (k : Nat) (rank : E → Nat) (p : Word E) :
    cost (price k rank) p = p.length * 2^k + secondary rank p := by
  induction p with
  | nil => simp [cost,secondary,stripIds]
  | cons x p ih =>
    simp [price, secondary, stripIds, Nat.succ_mul, ih, Nat.add_comm, Nat.add_assoc,
      Nat.add_left_comm]

theorem secondary_bit {rank : E → Nat} {s t : V} {p : Word E}
    (h : Traverses R s p t) (hs : Simple R s p) (inj : Function.Injective rank) (i : Nat) :
    (secondary rank p).testBit i = true ↔ i ∈ (stripIds p).map rank := by
  simpa [secondary,List.map_map,Function.comp_def] using sum_pow_bit (h.rank_nodup hs inj) i

theorem secondary_lt {k : Nat} {rank : E → Nat} {s t : V} {p : Word E}
    (h : Traverses R s p t) (hs : Simple R s p) (inj : Function.Injective rank)
    (hr : ∀ i ∈ stripIds p, rank i < k) : secondary rank p < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases hb : (secondary rank p).testBit i with
  | false => rfl
  | true =>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((secondary_bit h hs inj i).mp hb)
    have := hr j hj
    omega


theorem cost_price_div {k : Nat} {rank : E → Nat} {s t : V} {p : Word E}
    (h : Traverses R s p t) (hs : Simple R s p) (inj : Function.Injective rank)
    (hr : ∀ i, rank i < k) : cost (price k rank) p / 2^k = p.length := by
  have hh := secondary_lt h hs inj (fun i _ => hr i)
  rw [cost_price, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hh, Nat.zero_add]

theorem primary_bound {k : Nat} {rank : E → Nat} {s t u : V} {p q : Word E}
    (h : Traverses R s p t) (g : Traverses R s q u)
    (hs : Simple R s p) (hg : Simple R s q) (inj : Function.Injective rank)
    (hr : ∀ i, rank i < k) (hc : cost (price k rank) p ≤ cost (price k rank) q) :
    p.length ≤ q.length := by
  have hh := Nat.div_le_div_right (c := 2^k) hc
  rwa [cost_price_div h hs inj hr,cost_price_div g hg inj hr] at hh

/-- Two distinct simple routes from the same start cannot tie using these prices. -/
theorem eq_of_cost_price {k : Nat} {rank : E → Nat} {s t u : V} {p q : Word E}
    (h : Traverses R s p t) (g : Traverses R s q u)
    (sep : ∀ e, R e false ≠ R e true)
    (hs : Simple R s p) (hg : Simple R s q)
    (inj : Function.Injective rank) (hr : ∀ i, rank i < k)
    (hc : cost (price k rank) p = cost (price k rank) q) :
    p = q := by
  have hl := Nat.le_antisymm (primary_bound h g hs hg inj hr (Nat.le_of_eq hc))
    (primary_bound g h hg hs inj hr (Nat.le_of_eq hc.symm))
  have hs' : secondary rank p = secondary rank q := by
    rw [cost_price,cost_price,hl] at hc
    exact Nat.add_left_cancel hc
  refine h.eq_of_support g sep hs hg (fun i => ?_)
  have bit_eq := congrArg (fun n => n.testBit (rank i)) hs'
  have map_mem (b : Word E) : rank i ∈ (stripIds b).map rank ↔ i ∈ stripIds b := by
    constructor
    · intro hi
      obtain ⟨j,hj,hij⟩ := List.mem_map.mp hi
      exact inj hij ▸ hj
    · intro hi
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [← map_mem p,← map_mem q,← secondary_bit h hs inj,← secondary_bit g hg inj,bit_eq]

private theorem least_nat {A : Nat → Prop} (n : Nat) (hn : A n) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m < n, A m
    · obtain ⟨m,hm,ha⟩ := h
      exact ih m hm ha
    · exact ⟨n,hn,fun k hk => by
        by_cases hh : n ≤ k
        · exact hh
        · exact False.elim (h ⟨k,by omega,hk⟩)⟩

/-- A common exact integral metric uniquely minimizes to *any* nonempty
reachable target set. This directly models nearest incident faces, so there
is no need to change the metric by adding a terminal dummy per target. -/
theorem unique_to_exists {k : Nat} {rank : E → Nat} {T : V → Prop} {s : V}
    (sep : ∀ e, R e false ≠ R e true)
    (inj : Function.Injective rank) (hr : ∀ i, rank i < k)
    (reachable : ∃ p t, Traverses R s p t ∧ T t) :
    ∃ p t, UniqueTo R (price k rank) T s p t := by
  obtain ⟨p₀,t₀,h₀,ht₀⟩ := reachable
  let A (n : Nat) := ∃ p t, Traverses R s p t ∧ T t ∧ cost (price k rank) p = n
  obtain ⟨m,⟨p,t,hp,ht,hm⟩,hmin⟩ := least_nat (A := A) _ ⟨p₀,t₀,h₀,ht₀,rfl⟩
  have hp0 : ∀ e, 0 < price k rank e := fun _ => Nat.add_pos_left (Nat.two_pow_pos _) _
  have opt : ∀ {q u}, Traverses R s q u → T u → cost (price k rank) p ≤ cost (price k rank) q := by
    intro q u hq hu
    exact hm ▸ hmin _ ⟨q,u,hq,hu,rfl⟩
  refine ⟨p,t,⟨hp,ht,opt,?_⟩⟩
  intro q u hq hu eq
  have hp' := hp.simple_of_optimal hp0 (fun _ hw => opt hw ht)
  have hq' := hq.simple_of_optimal hp0 (fun _ hw => eq ▸ opt hw hu)
  exact eq_of_cost_price hp hq sep hp' hq' inj hr eq

@[simp] theorem rooms_length (R : E → Bool → V) (s : V) (p : Word E) :
    (rooms R s p).length = p.length + 1 := by simp [rooms]

/-- The two room indices around each physical strip agree exactly with
its physical mouths. This is the data used by a corridor-chain adapter. -/
theorem Traverses.indexed_step {s t : V} {p : Word E} (h : Traverses R s p t)
    (i : Nat) (hi : i < p.length) :
    R p[i].1 p[i].2 = (rooms R s p)[i]'(by simp; omega) ∧
    R p[i].1 (!p[i].2) = (rooms R s p)[i+1]'(by simp; omega) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons e b _ ih =>
    cases i with
    | zero => simp [rooms]
    | succ i =>
      simpa [rooms_cons] using ih i (by simpa using hi)


def indexedRoom (R : E → Bool → V) (s : V) (p : Word E)
    (i : Fin (p.length+1)) : V := (rooms R s p)[i.1]'(by simp)

def indexedStrip (p : Word E) (i : Fin p.length) : E := p[i.1].1

def indexedSide (p : Word E) (i : Fin p.length) : Bool := p[i.1].2

theorem Traverses.indexed_mouths {s t : V} {p : Word E} (h : Traverses R s p t)
    (i : Fin p.length) :
    R (indexedStrip p i) (indexedSide p i) = indexedRoom R s p i.castSucc ∧
    R (indexedStrip p i) (!indexedSide p i) = indexedRoom R s p i.succ := by
  exact h.indexed_step i.1 i.2

theorem indexedRoom_inj {s : V} {p : Word E} (hs : Simple R s p) :
    Function.Injective (indexedRoom R s p) := by
  intro i j hh
  exact Fin.ext ((List.Nodup.getElem_inj hs).mp hh)

theorem Traverses.indexedStrip_inj {s t : V} {p : Word E} (h : Traverses R s p t)
    (hs : Simple R s p) : Function.Injective (indexedStrip p) := by
  intro i j hh
  have hi : i.1 < (stripIds p).length := by simp [stripIds]
  have hj : j.1 < (stripIds p).length := by simp [stripIds]
  have h' : (stripIds p)[i.1]'hi = (stripIds p)[j.1]'hj := by
    simpa [indexedStrip,stripIds] using hh
  exact Fin.ext ((List.Nodup.getElem_inj (h.nodup_strips hs)).mp h')

theorem UniqueTo.simple {w : E → Nat} {T : V → Prop} {s t : V} {p : Word E}
    (gp : UniqueTo R w T s p t) (positive : ∀ i, 0 < w i) : Simple R s p :=
  gp.walk.simple_of_optimal positive (fun _ hw => gp.optimal hw gp.final)

theorem UniqueTo.simple_factor {w : E → Nat} {T : V → Prop} {s x y t : V}
    {a b c : Word E} (gp : UniqueTo R w T s (a++b++c) t) (positive : ∀ i, 0 < w i)
    (ha : Traverses R s a x) (hb : Traverses R x b y) (hc : Traverses R y c t) :
    Simple R x b :=
  (gp.factor ha hb hc).simple positive

#print axioms UniqueTo.common_chain
#print axioms unique_to_exists
#print axioms Traverses.indexed_mouths
#print axioms Traverses.indexedStrip_inj

end Kuratowski.RouteGeodesic
