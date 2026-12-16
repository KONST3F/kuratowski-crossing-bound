import Kuratowski.MixedMenus
import Kuratowski.NodalSparse
import Kuratowski.MixedCredit

/-! Explicit packets for a mixed thread and the three contacts
of a single nodal class. Also the one packet with two contacts
in the opposite class when the standard carrier is unavailable. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch Nodal
  FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E}
    [Fintype V] [LinearOrder V] (P : Plan G F .K33)
open Bank
variable {C : P.Com} {r : P.Thread} {i j : Kind.K33.Edge} {s : Bool}
    {x y z : V}

def host6 (s : Bool) (a b : Fin 3) : Kind.K33.Edge := if s then (b,a) else (a,b)

theorem host6_edge (p q : Perm3) (s : Bool) (a b : Fin 3) :
    (Aut.six p q s).e (a,b)=host6 s (p a) (q b) := by cases s <;> rfl

theorem host6_left (p q : Perm3) (s : Bool) (a : Fin 3) :
    (Aut.six p q s).v (left a)=bank s (p a) := by cases s <;> rfl

theorem host6_right (p q : Perm3) (s : Bool) (a : Fin 3) :
    (Aut.six p q s).v (right a)=bank (!s) (q a) := by cases s <;> rfl

theorem bank_injective (s : Bool) : Function.Injective (bank s) := by
  intro i j h
  cases s
  · exact Sum.inl.inj h
  · exact Sum.inr.inj h

def special_contacts := TripodAttach.leaves (left 1) (right 0) (right 1)

theorem special_inj : Function.Injective special_contacts := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def packet210 :
    Menu old10 (together (one (.inl (left 0)) (.inr 0)) (three (fun i => .inl (bank false i)))) 2 := by
  have eq : three (K:=.K33) (m:=1) (fun i => .inl (bank false i)) = second210 := by
    unfold second210; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu210

def packet217 :
    Menu old10 (together (one (.inl (left 0)) (.inr 0)) (three (fun i => .inl (bank true i)))) 2 := by
  have eq : three (K:=.K33) (m:=1) (fun i => .inl (bank true i)) = second217 := by
    unfold second217; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu217

def packet220 :
    Menu old10 (together (one (.inl (left 1)) (.inr 0)) (three (fun i => .inl (bank false i)))) 2 := by
  have eq : three (K:=.K33) (m:=1) (fun i => .inl (bank false i)) = second220 := by
    unfold second220; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu220

def packet230 :
    Menu old10 (together (one (.inl (left 1)) (.inr 0)) (three (fun i => .inl (bank true i)))) 2 := by
  have eq : three (K:=.K33) (m:=1) (fun i => .inl (bank true i)) = second230 := by
    unfold second230; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu230

def packet238 :
    Menu old50 (together (one (.inr 0) (.inr 1)) (three (fun i => .inl (bank false i)))) 2 := by
  have eq : three (K:=.K33) (m:=2) (fun i => .inl (bank false i)) = second238 := by
    unfold second238; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu238

def packet241 :
    Menu old50 (together (one (.inr 0) (.inr 1)) (three (fun i => .inl (bank true i)))) 2 := by
  have eq : three (K:=.K33) (m:=2) (fun i => .inl (bank true i)) = second241 := by
    unfold second241; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu241

def packet245 :
    Menu old79 (together (one (.inr 0) (.inr 1)) (three (fun i => .inl (bank false i)))) 2 := by
  have eq : three (K:=.K33) (m:=2) (fun i => .inl (bank false i)) = second245 := by
    unfold second245; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu245

def packet228 :
    Menu old10 (together (one (.inl (left 1)) (.inr 0)) (three (fun i => .inl (special_contacts i)))) 1 := by
  have eq : three (K:=.K33) (m:=1) (fun i => .inl (special_contacts i)) = second228 := by
    unfold second228; congr 1; funext i; fin_cases i <;> rfl
  rw [eq]
  exact menu228

theorem one_mark6 (A : Aut .K33) (ha : A.e (0,0)=i)
    (hi : (P.D.wire i).Interior (P.source r).val) :
    ∃ M : Marks (A.on P.D) old10, M.place (.inr 0)=(P.source r).val := by
  have h : ∀j : Fin 1, (P.D.wire (A.e (old10.carrier j))).Interior (P.source r).val := by
    intro j
    have hh : old10.carrier j=(0,0) := by fin_cases j; rfl
    rwa [hh,ha]
  obtain ⟨M,hm⟩ := insert_marks A (fun _ => (P.source r).val)
    (X:=old10) (fun _ _ _ => Subsingleton.elim _ _) h
  exact ⟨M,hm 0⟩

theorem two_marks6 {l : ℕ} (X : Cut .K33 2 l) (A : Aut .K33) (ha : A.e (X.carrier 0)=i)
    (hb : A.e (X.carrier 1)=j) (sep : X.carrier 0 ≠ X.carrier 1)
    (hi : (P.D.wire i).Interior (P.source r).val)
    (hj : (P.D.wire j).Interior (P.target r).val) :
    ∃ M : Marks (A.on P.D) X, M.place (.inr 0)=(P.source r).val ∧
      M.place (.inr 1)=(P.target r).val := by
  let v : Fin 2 → V := ![(P.source r).val,(P.target r).val]
  have h : ∀t : Fin 2, (P.D.wire (A.e (X.carrier t))).Interior (v t) := by
    intro t
    fin_cases t
    · change (P.D.wire (A.e (X.carrier 0))).Interior _; rw [ha];exact hi
    · change (P.D.wire (A.e (X.carrier 1))).Interior _; rw [hb];exact hj
  have inj : Function.Injective X.carrier := by
    intro a b e
    fin_cases a <;> fin_cases b
    · rfl
    · exact (sep e).elim
    · exact (sep e.symm).elim
    · rfl
  obtain ⟨M,hm⟩ := insert_marks A v (X:=X) inj h
  exact ⟨M,hm 0,hm 1⟩

#print axioms packet228
#print axioms two_marks6
end
end Kuratowski.OnePart.Plan
