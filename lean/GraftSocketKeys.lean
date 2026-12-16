import GraftBlueprint
import ResumeGeometryPost
import Kuratowski.LaneAddress
import Kuratowski.MarkedSpots

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)

abbrev Widths : P.M.Segment → ℕ := fun _ => P.width
abbrev SocketKey := P.Sockets P.Widths ⊕ Σ C : P.Com, P.ComHalf C
abbrev InsideJob := Σ C : P.Com, {e : InsideE P.D F C // e∉(P.tree C).edges}
abbrev ReturnJob := Σ C : P.Com, P.Return C
abbrev PrivateJob := P.InsideJob ⊕ P.ReturnJob
abbrev Tip := P.Tag ⊕ (P.PrivateJob × Bool)
def privateRoom : P.PrivateJob → ℕ
  | .inl ⟨C,_⟩ => P.chairs (.inl C)
  | .inr ⟨C,_⟩ => P.chairs (.inl C)

theorem physicalSlot_inj (C : P.Com) : Function.Injective (P.physicalSlot C) := by
  intro a b h
  exact half_injective _ _ _ _ _ (congrArg Subtype.val h)

def tipSocket : P.Tip → P.SocketKey
  | .inl (.inl (t,true)) => .inl (.inl (.inr (.inl t)))
  | .inl (.inl (.inl ⟨C,l⟩,false)) => .inr ⟨C,P.physicalSlot C (.inr l.val)⟩
  | .inl (.inl (.inr e,false)) => .inl (.inl (.inl e))
  | .inl (.inr (s,b,j)) => .inl (.inr (⟨s,j⟩,b))
  | .inr (.inl ⟨C,e⟩,b) => .inr ⟨C,P.physicalSlot C (.inl (e,b))⟩
  | .inr (.inr ⟨C,l⟩,false) => .inr ⟨C,P.physicalSlot C (.inr l.val)⟩
  | .inr (.inr ⟨C,l⟩,true) => .inl (.inl (.inr (.inr ⟨C,l⟩)))

private theorem outgoing_return_ne (C : P.Com) (l : P.Out C) (m : P.Return C) :
    l.val ≠ m.val := fun h => l.property (h.symm ▸ m.property)

private theorem inner_eq {C D : P.Com} (a : PhysicalStub P.D F C (P.tree C) (P.a C))
    (b : PhysicalStub P.D F D (P.tree D) (P.a D))
    (h : (⟨C,P.physicalSlot C a⟩ : Σ C : P.Com, P.ComHalf C) = ⟨D,P.physicalSlot D b⟩) :
    HEq a b := by
  obtain ⟨rfl,he⟩ := Sigma.mk.inj h
  exact heq_of_eq (P.physicalSlot_inj C (eq_of_heq he))

theorem tipSocket_inj : Function.Injective P.tipSocket := by
  intro x y he
  rcases x with ((⟨(⟨C,l⟩|e),(_|_)⟩|⟨s,b,j⟩)|⟨⟨C,x⟩|⟨C,x⟩,(_|_)⟩) <;>
    rcases y with ((⟨(⟨D,m⟩|f),(_|_)⟩|⟨t,c,k⟩)|⟨⟨D,y⟩|⟨D,y⟩,(_|_)⟩) <;>
    simp only [tipSocket,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,Sigma.mk.injEq] at he ⊢
  all_goals try simp only [and_true,and_false,heq_iff_eq] at he ⊢
  all_goals try exact he
  all_goals try exact ⟨he.1.1,he.2,he.1.2⟩
  all_goals
    obtain ⟨rfl,h⟩ := he
    have H := P.physicalSlot_inj _ (eq_of_heq h)
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,and_true,and_false] at H
  all_goals first
    | exact ⟨rfl,heq_of_eq H⟩
    | exact ⟨rfl,heq_of_eq (Subtype.ext H)⟩
    | exact (P.outgoing_return_ne _ l y H).elim
    | exact (P.outgoing_return_ne _ m x H.symm).elim

def tagToSocket : P.Tag ↪ P.SocketKey :=
  Function.Embedding.inl.trans ⟨P.tipSocket,P.tipSocket_inj⟩

end
end Kuratowski.OnePart.Plan
