import Kuratowski.TwinPaint

/-! Local combinatorics of a doubled lane. The original boundary of
each slot uses the first copy on entry and the last on exit. Each
selected internal vertex splits into two quadrivalent vertices. An
old bend is completed by free, unpaired gaps and a zero-price turn. -/
namespace Kuratowski.Twin
open Rotation
open scoped Classical
noncomputable section

inductive Slot (α : Type)
  | front (x : α)
  | back (x : α)
  | link (x : α)
  | gap (x : α)
  deriving DecidableEq

structure Plate (α : Type) where
  x : α
  z : α
  side : Option (α×α)

structure Flags (α : Type) where
  on : α→Bool
  joint : α→Bool
  bend : α→Bool

variable {α β : Type}
open Slot

def Slot.base : Slot α → α
  | front d | back d | link d | gap d => d

def Plate.word (t : Plate α) : List α := match t.side with
  | none => [t.x,t.z]
  | some (y,w) => [t.x,y,t.z,w]

def Plate.ports (δ : Flags α) (t : Plate α) : List (α×α) :=
  if δ.on t.x then [(t.x,t.z)] else []

def Plate.regular (δ : Flags α) (t : Plate α) : Prop :=
  δ.on t.z = δ.on t.x ∧
  (∀ y w,t.side=some (y,w) → δ.on y=false ∧ δ.on w=false) ∧
  (∀ d∈t.word,δ.joint d=true ∧ δ.bend d=t.side.isNone)

def Plate.inflate (δ : Flags α) (t : Plate α) : List (Quad (Slot α)) :=
  let y := (t.side.map (fun p => front p.1)).getD (gap t.x)
  let w := (t.side.map (fun p => front p.2)).getD (gap t.z)
  if δ.on t.x then
    [⟨front t.x,link t.x,back t.z,w⟩,⟨front t.z,link t.z,back t.x,y⟩]
  else [⟨front t.x,y,front t.z,w⟩]

def firstPair (δ : Flags α) (d : α) : List (Slot α) :=
  if δ.on d then [front d,back d] else [front d]
def lastSlot (δ : Flags α) (d : α) := if δ.on d then back d else front d

def slab (δ : Flags α) (d : α) :=
  firstPair δ d ++ (if δ.on d && δ.joint d then [link d] else []) ++
    (if δ.bend d then [gap d] else [])

def rows (O : FaceBook α) (P : List (Plate α)) := O ++ P.map Plate.word
def upRows (δ : Flags α) (O : FaceBook α) (P : List (Plate α)) :=
  O.map (List.flatMap (firstPair δ)) ++ (P.flatMap (Plate.inflate δ)).map Quad.word

def selected (δ : Flags α) (R : List (α×α)) := R.filter (fun p => δ.on p.1)
def bars (δ : Flags α) (P : List (Plate α)) := P.flatMap (Plate.ports δ)
def cables (δ : Flags α) (R : List (α×α)) :=
  R.flatMap (fun p => if δ.on p.1 then [(front p.1,back p.2),(front p.2,back p.1)]
    else [(front p.1,front p.2)])
def upPairs (δ : Flags α) (P : List (Plate α)) (R : List (α×α)) :=
  cables δ R ++ (bars δ P).map (Prod.map link link)

structure Layout [DecidableEq α] (δ : Flags α) (O : FaceBook α) (P : List (Plate α))
    (R : List (α×α)) : Prop where
  surface : Surface (rows O P) R
  terminals : ∀ d ∈ O.flatten,δ.joint d=false ∧ δ.bend d=false
  regular : ∀ t∈P,t.regular δ
  sync : ∀ p∈R,δ.on p.2=δ.on p.1
  covered : ∀ d∈(rows O P).flatten,δ.on d=true → d∈pairedDarts R

theorem plate_length (δ : Flags α) (P : List (Plate α)) :
    (P.flatMap (Plate.inflate δ)).length=P.length+(bars δ P).length := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    cases h : δ.on t.x <;>
      simp only [bars,List.flatMap_cons,List.length_append,Plate.ports,h,Plate.inflate,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_nil] at ih ⊢ <;> omega

theorem up_length (δ : Flags α) (O : FaceBook α) (P : List (Plate α)) :
    (upRows δ O P).length=(rows O P).length+(bars δ P).length := by
  simp only [upRows,rows,List.length_append,List.length_map,plate_length,Nat.add_assoc]

theorem cable_length (δ : Flags α) (R : List (α×α)) :
    (cables δ R).length=R.length+(selected δ R).length := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    cases h : δ.on p.1 <;> simp [cables,selected,h] at ih ⊢ <;> omega

theorem upPairs_length (δ : Flags α) (P : List (Plate α)) (R : List (α×α)) :
    (upPairs δ P R).length=R.length+(selected δ R).length+(bars δ P).length := by
  simp only [upPairs,List.length_append,List.length_map,cable_length]

theorem interleave (A B C D : List α) :
    (A++B++(C++D)).Perm (A++C++(B++D)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

theorem flat_join (L : List α) (f g : α→List β) :
    (L.flatMap (fun a => f a ++ g a)).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    exact (ih.append_left _).trans (interleave _ _ _ _)

theorem spread_path (f : α→β) (s : α→List β) (a b : α) (L : List α) :
    pathArcs (f a) (s a ++ L.flatMap (fun x => f x::s x)) (f b) =
      (pathArcs a L b).flatMap (fun p => pathArcs (f p.1) (s p.1) (f p.2)) := by
  induction L generalizing a with
  | nil => simp [pathArcs]
  | cons d L ih =>
    rw [List.flatMap_cons,List.cons_append,pathArcs_break,ih,pathArcs,List.flatMap_cons]

theorem spread_cycle (f : α→β) (s : α→List β) (L : List α) :
    cycleArcs (L.flatMap (fun x => f x::s x)) =
      (cycleArcs L).flatMap (fun p => pathArcs (f p.1) (s p.1) (f p.2)) := by
  cases L with
  | nil => rfl
  | cons x L =>
    rw [List.flatMap_cons,List.cons_append]
    exact spread_path f s x x L

theorem spread_book (f : α→β) (s : α→List β) (W : FaceBook α) :
    faceArcs (W.map (List.flatMap (fun x => f x::s x))) =
      (faceArcs W).flatMap (fun p => pathArcs (f p.1) (s p.1) (f p.2)) := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    simp only [faceArcs,List.map_cons,List.flatMap_cons,spread_cycle,List.flatMap_append] at ih ⊢
    rw [ih]

theorem spread_nonempty (f : α→β) (s : α→List β) {W : FaceBook α}
    (h : ∀ w∈W,w≠[]) :
    ∀ w∈W.map (List.flatMap (fun x => f x::s x)),w≠[] := by
  intro w hw
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  cases l
  · exact (h _ hl).elim rfl
  · simp

#print axioms spread_book
end
end Kuratowski.Twin
