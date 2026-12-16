import Kuratowski.MarkedSpots
import Kuratowski.LaneStacks

/-! A coordinate sketch for the terminal slots after grafting the
notches. It has no reference to a crossing pattern or to an optimization
of the strip permutations. -/
namespace Kuratowski.OnePart
open Classical CoreBridges Omega FrameAdapter Protected PhysicalNotch FiniteRoutes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 65536
attribute [local instance] feetFintype Mode.eqEdge FiniteWitness.vertexDE
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

namespace Mode
variable (M : Mode k)

theorem spot_inj {r : ℕ} {a b : M.Landing}
    (ha : M.habitat r a) (hb : M.habitat r b) (h : M.spot r a=M.spot r b) : a=b := by
  have id {s b t c} (he : (M.here r).idxOf (M.half s b) = (M.here r).idxOf (M.half t c))
      (hs : M.roomId s b=r) : s=t ∧ b=c := by
    have mem : M.half s b ∈ M.here r := by rw [← hs]; exact M.side_in s b
    have eq := (List.idxOf_inj mem).mp he
    exact ⟨congrArg (fun d => d.1.val) eq,congrArg Prod.snd eq⟩
  rcases a with x|⟨s,u⟩ <;> rcases b with y|⟨t,v⟩
  · rcases x with x|i <;> rcases y with y|j
    · simp only [spot,Nat.add_right_cancel_iff] at h
      have mem : vertexCode k x ∈ ((M.chambers[r]?).getD []).rotate 1 :=
        List.mem_rotate.mpr ha
      have he := (List.idxOf_inj mem).mp (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) h)
      have eq := peak_inj k (a₁:=.inl x) (a₂:=.inl y) he
      rw [Sum.inl.inj eq]
    · rw [spot,spot] at h; cases he : M.markSide j <;> rw [he] at h <;> simp [Bool.toNat] at h <;> omega
    · rw [spot,spot] at h; cases he : M.markSide i <;> rw [he] at h <;> simp [Bool.toNat] at h <;> omega
    rw [spot,spot] at h
    have hi : M.roomId (.inl i) (M.markSide i)=r := (M.side_mark i).trans (Eq.symm ha)
    have he := id (t:=.inl j) (c:=M.markSide j) (by
      cases hu : M.markSide i <;> cases hv : M.markSide j <;> rw [hu,hv] at h <;>
        simp [Bool.toNat] at h <;> omega) hi
    rw [Sum.inl.inj he.1]
  · rcases x with x|i
    · rw [spot,spot] at h; cases v <;> simp [Bool.toNat] at h <;> omega
    rw [spot,spot] at h
    have hi : M.roomId (.inl i) (M.markSide i)=r := (M.side_mark i).trans (Eq.symm ha)
    have he := id (t:=t) (c:=v) (by
      cases v <;> cases hu : M.markSide i <;> rw [hu] at h <;>
        simp [Bool.toNat] at h <;> omega) hi
    rw [← he.1,← he.2] at h
    cases hu : M.markSide i <;> rw [hu] at h <;> simp [Bool.toNat] at h
  · rcases y with y|j
    · rw [spot,spot] at h; cases u <;> simp [Bool.toNat] at h <;> omega
    rw [spot,spot] at h
    have he := id (s:=s) (b:=u) (t:=.inl j) (c:=M.markSide j) (by
      cases u <;> cases hv : M.markSide j <;> rw [hv] at h <;>
        simp [Bool.toNat] at h <;> omega) ha
    rw [he.1,he.2] at h
    cases hv : M.markSide j <;> rw [hv] at h <;> simp [Bool.toNat] at h
  · rw [spot,spot] at h
    have he := id (s:=s) (b:=u) (t:=t) (c:=v) (by
      cases u <;> cases v <;> simp [Bool.toNat] at h <;> omega) ha
    rw [he.1,he.2]
end Mode

namespace Plan
variable [Fintype V] [LinearOrder V] (P : Plan G F k)

def deck : P.Thread → P.MouthSlot
  | .inl ⟨C,_⟩ => .inl C
  | .inr e => .inr (.inl e)

def person (r : P.Thread) (b : Bool) : P.MouthSlot :=
  if b then .inr (.inr (.inl r)) else P.deck r

def legIndex (C : P.Com) (l : Leg P.D F C (P.a C)) : ℕ :=
  (P.ports C).idxOf (l.val.edge.val,footSide P.D F C l.val)

def portRank : P.Thread → ℕ
  | .inl ⟨C,l⟩ => P.legIndex C l.val
  | .inr _ => 0

def primary : P.Tag → P.M.Landing
  | .inl (r,b) => .inl (site P.D (P.stump r b))
  | .inr (s,b,_) => .inr (s,b)

theorem person_pos (r : P.Thread) (b : Bool) :
    P.atSite (P.person r b) = P.stump r b := by
  cases b <;> rcases r with ⟨C,l⟩|e <;> rfl

theorem primary_key (st : P.Lanes) (i : ℕ) (r : P.Thread) (b : Bool) :
    P.primary (P.key st i r b) = P.spotAt i r b := by
  simp only [primary,key,spotAt,Mode.arrival]
  cases Lanes.neighbour (P.route r) i b <;> cases b <;> rfl

namespace Address
variable {P} {α : Type} [DecidableEq α] (A : P.Address α)

structure Sketch (U : P.Seating) : Prop where
  seats : U.seats=P.chairs
  valid : ∀ i x,A.tag x∈A.words i → P.M.habitat i (P.primary x)
  trend : ∀ i x y,A.tag x∈A.words i → A.tag y∈A.words i →
    P.M.spot i (P.primary x)<P.M.spot i (P.primary y) → A.rank i x<A.rank i y
  marks : ∀ i r b s c j,A.tag (.inl (r,b))∈A.words i → A.tag (.inl (s,c))∈A.words i →
    site P.D (P.stump r b)=.inr j → site P.D (P.stump s c)=.inr j →
    (if P.M.readUp j then (P.stump r b).val < (P.stump s c).val
      else (P.stump s c).val < (P.stump r b).val) →
    A.rank i (.inl (r,b))<A.rank i (.inl (s,c))
  tracks : ∀ i b j j', (if b then j' < j else j < j') →
    A.trackIdx i b j < A.trackIdx i b j'
  mouth : ∀ i r b s c,A.tag (.inl (r,b))∈A.words i → A.tag (.inl (s,c))∈A.words i →
    P.stump r b=P.stump s c → [P.person r b,P.person s c].Sublist U.order →
    A.rank i (.inl (r,b))<A.rank i (.inl (s,c))
  inner : ∀ i r s,A.tag (.inl (r,false))∈A.words i → A.tag (.inl (s,false))∈A.words i →
    P.deck r=P.deck s → P.portRank r<P.portRank s →
    A.rank i (.inl (r,false))<A.rank i (.inl (s,false))

#print axioms Mode.spot_inj
end Address
end Plan
end
end Kuratowski.OnePart
