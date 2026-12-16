import WitnessRealize
import Kuratowski.K5ADDoubleLoss

/-! A purely finite certificate language. Decisions for tables run in the
kernel. A table describes consecutive paths; the interpretation proves
a genuine subdivision without trusting the template discovery procedure. -/
namespace Kuratowski.FiniteWitness
open K5ADDoubleLoss (Table)
attribute [local instance] vertexDE edgeDE
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
variable {K : Kind} {m l c t : ℕ} {C : Cut K m l} {F : Exterior K m c t}

structure Word (U L : Type) where
  via : List U
  edges : List L

structure Book (C : Cut K m l) (F : Exterior K m c t) where
  target : Kind
  branch : target.Vertex → Slot K m c
  row : target.Edge → Word (Slot K m c) (Piece l t)
  fallback : Piece l t

namespace Book
variable (B : Book C F)
def n (e : B.target.Edge) : ℕ := (B.row e).via.length+1

def vx (e : B.target.Edge) (i : Fin (B.n e+1)) : Slot K m c :=
  if i.val=0 then B.branch (B.target.graph.ends e).1
  else (B.row e).via.getD (i.val-1) (B.branch (B.target.graph.ends e).2)
def ex (e : B.target.Edge) (i : Fin (B.n e)) : Piece l t :=
  (B.row e).edges.getD i.val B.fallback

def Check : Prop :=
  (∀ i j, B.branch i=B.branch j → i=j) ∧
  (∀ j, (B.row j).edges.length=B.n j) ∧
  (∀ j i k, B.vx j i=B.vx j k → i=k) ∧
  (∀ j i k, B.ex j i=B.ex j k → i=k) ∧
  (∀ j, B.vx j 0=B.branch (B.target.graph.ends j).1) ∧
  (∀ j, B.vx j (Fin.last (B.n j))=B.branch (B.target.graph.ends j).2) ∧
  (∀ j i, (graph C F).ends (B.ex j i)=(B.vx j i.castSucc,B.vx j i.succ)
         ∨ (graph C F).ends (B.ex j i)=(B.vx j i.succ,B.vx j i.castSucc)) ∧
  (∀ j b i, i≠0 → i≠Fin.last (B.n j) → B.vx j i≠B.branch b) ∧
  (∀ j k, j≠k → ∀ i p,
    i≠0 → i≠Fin.last (B.n j) → p≠0 → p≠Fin.last (B.n k) → B.vx j i≠B.vx k p) ∧
  (∀ j k, j≠k → ∀ i p, B.ex j i≠B.ex k p) ∧
  (∀ f : Fin t, ∃ j i, B.ex j i=Sum.inr f)

instance : Decidable B.Check := by
  unfold Check
  infer_instance

variable (h : B.Check)
def toTable : Table B.target.graph (graph C F) where
  branch := ⟨B.branch,fun _ _ h' => h.1 _ _ h'⟩
  n := B.n
  vx := B.vx
  ex := B.ex
  pos := fun _ => Nat.succ_pos _
  vx_inj := fun e _ _ he => h.2.2.1 e _ _ he
  ex_inj := fun e _ _ he => h.2.2.2.1 e _ _ he
  first := h.2.2.2.2.1
  last := h.2.2.2.2.2.1
  adjacent := h.2.2.2.2.2.2.1
  avoid := h.2.2.2.2.2.2.2.1
  inner_disj := h.2.2.2.2.2.2.2.2.1
  edges_disj := h.2.2.2.2.2.2.2.2.2.1

def choice : Choice C F := ⟨B.target,(B.toTable h).subdivision⟩
theorem covered : Covered (B.choice h) :=
  fun i => ((B.toTable h).mem_support _).mpr (h.2.2.2.2.2.2.2.2.2.2 i)

def marked (i : Fin l) : Prop := ∃ j p, B.ex j p=Sum.inl i
instance (i : Fin l) : Decidable (B.marked i) := by unfold marked; infer_instance

theorem marked_iff (i : Fin l) : B.marked i ↔ Sum.inl i ∈ (B.choice h).2.edges :=
  ((B.toTable h).mem_support _).symm

end Book

variable {N : ℕ}

def DistinctMasks (B : Fin N → Book C F) : Prop :=
  ∀ i j, i ≠ j → ∃ k, ¬ ((B i).marked k ↔ (B j).marked k)
instance (B : Fin N → Book C F) : Decidable (DistinctMasks B) := by
  unfold DistinctMasks; infer_instance

def menuOfBooks (hc : Valid C) (B : Fin N → Book C F) (hb : ∀ i, (B i).Check)
    (ht : DistinctMasks B) : Menu C F N where
  ok := hc
  option := fun i => (B i).choice (hb i)
  allOutside := fun i => (B i).covered (hb i)
  separate := by
    intro i j h
    obtain ⟨k,hk⟩ := ht i j h
    exact ⟨k,fun he => hk (((B i).marked_iff (hb i) k).trans
      (he.trans ((B j).marked_iff (hb j) k).symm))⟩

def menuSingle (hc : Valid C) (B : Book C F) (hb : B.Check) : Menu C F 1 where
  ok := hc
  option := fun _ => B.choice hb
  allOutside := fun _ => B.covered hb
  separate := fun i j h => (h (Subsingleton.elim i j)).elim

/-- Label order on the two prototypes, used only to abbreviate word tables. -/
def vertexNumber : (k : Kind) → k.Vertex → ℕ
  | .K5 => fun i => i.val
  | .K33 => Sum.elim (fun i => i.val) (fun i => i.val + 3)

def edgeNumber : (k : Kind) → k.Edge → ℕ
  | .K5 => fun e =>
    ([0,4,7,9,10] : List ℕ).getD e.val.1.val 0 + (e.val.2.val-e.val.1.val-1)
  | .K33 => fun e => 3*e.1.val+e.2.val

def book (C : Cut K m l) (F : Exterior K m c t)
    (target : Kind) (defaultSlot : Slot K m c) (defaultPiece : Piece l t)
    (vertices : List (Slot K m c)) (rows : List (Word (Slot K m c) (Piece l t))) :
    Book C F where
  target := target
  branch := fun i => vertices.getD (vertexNumber target i) defaultSlot
  row := fun e => rows.getD (edgeNumber target e) ⟨[],[]⟩
  fallback := defaultPiece

#print axioms menuOfBooks
end Kuratowski.FiniteWitness
