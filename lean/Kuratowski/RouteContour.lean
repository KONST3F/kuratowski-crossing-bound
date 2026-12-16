
import Kuratowski.EndpointSlots

/-! Route-forest contours obtained by sorting the actual prefix codes whose
digits are the local cyclic port rank, cut immediately after the arrival port.
No geometric chord alternation or crossing bound is asserted here. -/
namespace Kuratowski.RouteContour

open EndpointSlots

def lexLE (a b : List Nat) : Bool := decide (a = b) || a.lex b (fun x y => decide (x < y))

theorem lex_bool_iff (a b : List Nat) :
    a.lex b (fun x y => decide (x < y)) = true ↔ List.Lex (· < ·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [List.lex]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.lex.eq_2,Bool.false_eq_true,false_iff]
      intro h
      cases h
    | cons y ys =>
      simp only [List.lex.eq_3,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        beq_iff_eq,ih]
      constructor
      · intro h
        obtain (h | ⟨rfl,h⟩) := h
        · exact List.Lex.rel h
        · exact List.Lex.cons h
      · intro h
        cases h with
        | rel h => exact Or.inl h
        | cons h => exact Or.inr ⟨rfl,h⟩

theorem lexLE_iff (a b : List Nat) :
    lexLE a b = true ↔ a=b ∨ List.Lex (· < ·) a b := by
  simp [lexLE]

theorem lexLE_cons (a b : Nat) (as bs : List Nat) :
    lexLE (a::as) (b::bs) = true ↔ a < b ∨ (a=b ∧ lexLE as bs=true) := by
  rw [lexLE_iff,lexLE_iff]
  constructor
  · intro h
    obtain (h | h) := h
    · obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact Or.inr ⟨rfl,Or.inl rfl⟩
    · cases h with
      | rel h => exact Or.inl h
      | cons h => exact Or.inr ⟨rfl,Or.inr h⟩
  · intro h
    obtain (h | ⟨rfl,h⟩) := h
    · exact Or.inr (List.Lex.rel h)
    · exact h.elim (fun h => Or.inl (congrArg (List.cons a) h)) (fun h => Or.inr (List.Lex.cons h))

theorem lexLE_trans (a b c : List Nat) (hab : lexLE a b=true) (hbc : lexLE b c=true) :
    lexLE a c=true := by
  rw [lexLE_iff] at hab hbc ⊢
  obtain (rfl | hab) := hab
  · exact hbc
  · obtain (rfl | hbc) := hbc
    · exact Or.inr hab
    · exact Or.inr (List.lex_trans (fun h k => Nat.lt_trans h k) hab hbc)

theorem lexLE_total (a b : List Nat) : (lexLE a b || lexLE b a) = true := by
  rw [Bool.or_eq_true]
  induction a generalizing b with
  | nil =>
    left
    cases b <;> simp [lexLE,List.lex]
  | cons x xs ih =>
    cases b with
    | nil => right; rfl
    | cons y ys =>
      rw [lexLE_cons,lexLE_cons]
      obtain (h | rfl | h) := Nat.lt_trichotomy x y
      · exact Or.inl (Or.inl h)
      · exact (ih ys).elim (fun h => Or.inl (Or.inr ⟨rfl,h⟩))
          (fun h => Or.inr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inl h)

theorem lexLE_prefix_interval {p a b c : List Nat} (ha : p <+: a) (hc : p <+: c)
    (hab : lexLE a b=true) (hbc : lexLE b c=true) : p <+: b := by
  induction p generalizing a b c with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    cases a with
    | nil => obtain ⟨s,h⟩ := ha; contradiction
    | cons y ys =>
      obtain ⟨rfl,ha'⟩ := List.cons_prefix_cons.mp ha
      cases c with
      | nil => obtain ⟨s,h⟩ := hc; contradiction
      | cons z zs =>
        obtain ⟨rfl,hc'⟩ := List.cons_prefix_cons.mp hc
        cases b with
        | nil =>
          rw [lexLE_iff] at hab
          obtain (h | h) := hab <;> contradiction
        | cons w ws =>
          rw [lexLE_cons] at hab hbc
          have e : x = w := by omega
          subst w
          have H1 := hab.resolve_left (Nat.lt_irrefl _)
          have H2 := hbc.resolve_left (Nat.lt_irrefl _)
          exact List.cons_prefix_cons.mpr ⟨rfl,ih ha' hc' H1.2 H2.2⟩

variable {P A : Type} [BEq P] [LawfulBEq P]

/-- Rotate a true cyclic boundary list to the first port after the entry.
The entry itself is removed; the root sector may use an inert marker. -/
def readAfter (around : List P) (entry : P) : List P :=
  let k := rank around entry
  around.drop (k+1) ++ around.take k

theorem readAfter_cut (pre post : List P) (entry : P)
    (hN : (pre ++ entry::post).Nodup) :
    readAfter (pre ++ entry::post) entry = post ++ pre := by
  have hn : entry ∉ pre := fun hin => (List.nodup_append.mp hN).2.2 entry hin entry List.mem_cons_self rfl
  have h : rank (pre ++ entry::post) entry = pre.length := by
    rw [rank_append_right pre (entry::post) entry hn]
    simp [rank]
  simp [readAfter,h,List.drop_append]

def encode (orders : List P → List P) (pref : List P) : List P → List Nat
  | [] => []
  | p :: ps => rank (orders pref) p :: encode orders (pref ++ [p]) ps

def Placed (orders : List P → List P) (pref : List P) : List P → Prop
  | [] => True
  | p :: ps => p ∈ orders pref ∧ Placed orders (pref ++ [p]) ps

omit [LawfulBEq P] in
theorem encode_append (orders : List P → List P) (f l r : List P) :
    encode orders f (l ++ r) = encode orders f l ++ encode orders (f ++ l) r := by
  induction l generalizing f with
  | nil => simp [encode]
  | cons p ps ih =>
    simp only [List.cons_append,encode,ih,List.append_assoc,List.nil_append]

omit [LawfulBEq P] in
theorem encode_prefix (orders : List P → List P) (pref l r : List P) (h : l <+: r) :
    encode orders pref l <+: encode orders pref r := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨encode orders (pref++l) d,(encode_append orders pref l d).symm⟩

theorem rank_eq_of_membership (row : List P) {a b : P} (ha : a ∈ row) (hb : b ∈ row)
    (he : rank row a = rank row b) : a = b := by
  have H := portOrdinal_injective row ⟨a,ha⟩ ⟨b,hb⟩ (Fin.ext he)
  exact congrArg Subtype.val H

theorem encode_reflects_prefix (orders : List P → List P) (pref l r : List P)
    (hl : Placed orders pref l) (hr : Placed orders pref r)
    (h : encode orders pref l <+: encode orders pref r) : l <+: r := by
  induction l generalizing pref r with
  | nil => exact List.nil_prefix
  | cons a as ih =>
    cases r with
    | nil => obtain ⟨s,H⟩ := h; contradiction
    | cons b bs =>
      change _ ∧ _ at hl hr
      have ⟨he,h⟩ := List.cons_prefix_cons.mp h
      have e : a = b := rank_eq_of_membership (orders pref) hl.1 hr.1 he
      subst b
      exact List.cons_prefix_cons.mpr ⟨rfl,ih (pref++[a]) bs hl.2 hr.2 h⟩

theorem lexLe_common_digit (a : Nat) (l r : List Nat)
    (h : lexLE l r=true) : lexLE (a::l) (a::r)=true :=
  (lexLE_cons _ _ _ _).mpr (Or.inr ⟨rfl,h⟩)

theorem lexLE_common_prefix (l r pref : List Nat) (h : lexLE l r=true) :
    lexLE (pref++l) (pref++r)=true := by
  induction pref with
  | nil => exact h
  | cons a as ih => exact lexLe_common_digit a _ _ ih

omit [LawfulBEq P] in
theorem encode_diverging (orders : List P → List P) (base shared : List P)
    (a b : P) (l r : List P)
    (h : rank (orders (base ++ shared)) a < rank (orders (base ++ shared)) b) :
    lexLE (encode orders base (shared ++ a::l)) (encode orders base (shared ++ b::r)) = true := by
  simp only [encode_append,encode]
  apply lexLE_common_prefix
  exact (lexLE_cons _ _ _ _).mpr (Or.inl h)

/-- Every designated leaf uses a final special port, distinct from all
corridor ports, even if some other route transits the same physical room.
For split K5 terminal copies, the room order is indexed by the base,
so both copies can use the same physical terminal name. -/
def terminalWord {Corr End : Type} (steps : List Corr) (target : End) :
    List (Sum Corr End) := steps.map Sum.inl ++ [Sum.inr target]

theorem terminalWord_prefix {Corr End : Type} (p q : List Corr) (t u : End)
    (h : terminalWord p t <+: terminalWord q u) :
    p=q ∧ t=u := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil =>
      have H := (List.cons_prefix_cons.mp h).1
      exact ⟨rfl,Sum.inr.inj H⟩
    | cons a as =>
      have H := (List.cons_prefix_cons.mp h).1
      contradiction
  | cons a as ih =>
    cases q with
    | nil =>
      have H := (List.cons_prefix_cons.mp h).1
      contradiction
    | cons b bs =>
      have H := List.cons_prefix_cons.mp h
      have h' := ih bs H.2
      obtain ⟨rfl,rfl⟩ := h'
      have e := Sum.inl.inj H.1
      subst b
      exact ⟨rfl,rfl⟩


theorem lex_irrefl (a : List Nat) : ¬ List.Lex (· < ·) a a := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel h => exact (Nat.lt_irrefl _) h
    | cons h => exact ih h

theorem lexLE_not_reverse {a b : List Nat} (h : List.Lex (· < ·) a b) :
    ¬ lexLE b a = true := by
  intro H
  obtain (e | h') := (lexLE_iff b a).mp H
  · subst b
    exact lex_irrefl a h
  · exact lex_irrefl a (List.lex_trans (fun h k => Nat.lt_trans h k) h h')

theorem lex_shared_digits (l r digits : List Nat) (h : List.Lex (· < ·) l r) :
    List.Lex (· < ·) (digits++l) (digits++r) := by
  induction digits with
  | nil => exact h
  | cons a as ih => exact List.Lex.cons ih

omit [LawfulBEq P] in
theorem encode_diverging_strict (orders : List P → List P) (base shared : List P)
    (a b : P) (l r : List P)
    (h : rank (orders (base ++ shared)) a < rank (orders (base ++ shared)) b) :
    List.Lex (· < ·) (encode orders base (shared ++ a::l)) (encode orders base (shared ++ b::r)) := by
  simp only [encode_append,encode]
  apply lex_shared_digits
  exact List.Lex.rel h

def ofLeafList : List A → Contour A
  | [] => .empty
  | a :: as => .join (.leaf a) (ofLeafList as)

@[simp] theorem ofLeafList_leaves (l : List A) : (ofLeafList l).leaves = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ofLeafList,Contour.leaves,ih]

/-- Every path word uses actual outgoing ports of the rooms along it and its
*final port* in the target room. Its cyclic reading varies with the incoming
port, including when a target room is copied in the unfolded route tree.
The root uses a fixed inert marker at its own terminal sector. -/
structure Forest (P A : Type) where
  goals : List A
  word : A → List P
  cyclicAt : List P → List P
  entering : List P → P

def Forest.orders (F : Forest P A) (path : List P) : List P :=
  readAfter (F.cyclicAt path) (F.entering path)

def Forest.code (F : Forest P A) (x : A) : List Nat :=
  encode F.orders [] (F.word x)

def Forest.sorted (F : Forest P A) : List A :=
  F.goals.mergeSort (fun a b => lexLE (F.code a) (F.code b))

def Forest.contour (F : Forest P A) : Contour A :=
  ofLeafList F.sorted

omit [LawfulBEq P] in
@[simp] theorem Forest.contour_leaves (F : Forest P A) : F.contour.leaves = F.sorted :=
  ofLeafList_leaves _

omit [LawfulBEq P] in
theorem Forest.contour_perm (F : Forest P A) : F.contour.leaves.Perm F.goals := by
  rw [Forest.contour_leaves]
  exact List.mergeSort_perm _ _

omit [LawfulBEq P] in
theorem Forest.contour_uses_goals (F : Forest P A) {x : A} :
    x ∈ F.contour.leaves ↔ x ∈ F.goals := F.contour_perm.mem_iff

omit [LawfulBEq P] in
theorem Forest.contour_sorted (F : Forest P A) :
    F.contour.leaves.Pairwise (fun a b => lexLE (F.code a) (F.code b)=true) := by
  rw [Forest.contour_leaves]
  exact List.pairwise_mergeSort (le := fun a b => lexLE (F.code a) (F.code b))
    (fun a b c => lexLE_trans (F.code a) (F.code b) (F.code c))
    (fun a b => lexLE_total (F.code a) (F.code b)) F.goals

omit [LawfulBEq P] in
theorem Forest.contour_nodup (F : Forest P A) (h : F.goals.Nodup) :
    F.contour.leaves.Nodup :=
  F.contour_perm.symm.nodup h

variable [BEq A] [LawfulBEq A]

omit [LawfulBEq P] in
theorem Forest.weak_order_of_rank (F : Forest P A) {x y : A}
    (hx : x ∈ F.goals) (hy : y ∈ F.goals)
    (h : rank F.contour.leaves x ≤ rank F.contour.leaves y) :
    lexLE (F.code x) (F.code y)=true := by
  have Hx := List.idxOf_lt_length_iff.mpr (F.contour_uses_goals.mpr hx)
  have Hy := List.idxOf_lt_length_iff.mpr (F.contour_uses_goals.mpr hy)
  have X := List.getElem_idxOf Hx
  have Y := List.getElem_idxOf Hy
  obtain (he | hlt) := Nat.eq_or_lt_of_le h
  · have H : x = y := rank_eq_of_membership F.contour.leaves
      (F.contour_uses_goals.mpr hx) (F.contour_uses_goals.mpr hy) he
    subst y
    simp [lexLE]
  · have H := (List.pairwise_iff_getElem.mp F.contour_sorted) _ _ Hx Hy hlt
    simpa only [X,Y] using H

omit [LawfulBEq P] in
theorem Forest.rank_of_strict_code (F : Forest P A) {x y : A}
    (hx : x ∈ F.goals) (hy : y ∈ F.goals) (h : List.Lex (· < ·) (F.code x) (F.code y)) :
    rank F.contour.leaves x < rank F.contour.leaves y := by
  by_cases ht : rank F.contour.leaves x < rank F.contour.leaves y
  · exact ht
  · exact (lexLE_not_reverse h (F.weak_order_of_rank hy hx (Nat.le_of_not_gt ht))).elim

omit [LawfulBEq P] in
/-- If two routes first diverge at real ports a,b of the shared prefix's
final room, their leaf order is read from the order immediately after the
entry port of that room, not from either later room or its slot selection. -/
theorem Forest.rank_of_first_split (F : Forest P A) {x y : A} {a b : P}
    {shared tailX tailY : List P}
    (hx : x ∈ F.goals) (hy : y ∈ F.goals)
    (hX : F.word x = shared ++ a :: tailX) (hY : F.word y = shared ++ b :: tailY)
    (hOrder : rank (F.orders shared) a < rank (F.orders shared) b) :
    rank F.contour.leaves x < rank F.contour.leaves y := by
  apply F.rank_of_strict_code hx hy
  simp only [Forest.code,hX,hY]
  exact encode_diverging_strict _ [] _ _ _ _ _ hOrder

/-- Contiguous prefix sector in the produced contour: no foreign target can
lie between two occupants of this sector. The hypotheses only assert genuine
membership of physical ports in their specified room order. -/
theorem Forest.prefix_interval (F : Forest P A) {x y z : A} {branch : List P}
    (hx : x ∈ F.goals) (hy : y ∈ F.goals) (hz : z ∈ F.goals)
    (hBranch : Placed F.orders [] branch) (hyPlaced : Placed F.orders [] (F.word y))
    (hX : branch <+: F.word x) (hZ : branch <+: F.word z)
    (hXY : rank F.contour.leaves x ≤ rank F.contour.leaves y)
    (hYZ : rank F.contour.leaves y ≤ rank F.contour.leaves z) :
    branch <+: F.word y := by
  apply encode_reflects_prefix _ [] _ _ hBranch hyPlaced
  exact lexLE_prefix_interval (encode_prefix _ [] _ _ hX) (encode_prefix _ [] _ _ hZ)
    (F.weak_order_of_rank hx hy hXY) (F.weak_order_of_rank hy hz hYZ)

omit [BEq P] [LawfulBEq P] [BEq A] [LawfulBEq A] in
def terminalForest {Corr End : Type} (goals : List End) (route : End → List Corr)
    (cyclicAt : List (Sum Corr End) → List (Sum Corr End))
    (entry : List (Sum Corr End) → Sum Corr End) : Forest (Sum Corr End) End :=
  ⟨goals,(fun t => terminalWord (route t) t),cyclicAt,entry⟩

omit [BEq P] [LawfulBEq P] [BEq A] [LawfulBEq A] in
theorem terminalForest_no_prefix {Corr End : Type} (goals : List End) (route : End → List Corr)
    (cyclicAt : List (Sum Corr End) → List (Sum Corr End))
    (entry : List (Sum Corr End) → Sum Corr End) {s t : End} (hs : s ≠ t) :
    ¬ ((terminalForest goals route cyclicAt entry).word s <+:
      (terminalForest goals route cyclicAt entry).word t) := by
  intro h
  exact hs (terminalWord_prefix _ _ _ _ h).2

end Kuratowski.RouteContour

#print axioms Kuratowski.RouteContour.Forest.rank_of_first_split
#print axioms Kuratowski.RouteContour.Forest.prefix_interval
#print axioms Kuratowski.RouteContour.terminalForest_no_prefix
