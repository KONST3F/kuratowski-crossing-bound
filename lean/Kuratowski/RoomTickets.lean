import GraftJobIdentity
import Kuratowski.MarkedBudget

/-! A charged pair consists of two jobs in one physical face. Public
threads can be visible in several faces, but their crossings are unique;
private jobs live in just one face. -/
namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable {P : Plan G F k} (M : P.Mounted) (st : P.Lanes)

def rawAlt (r : ℕ) (u v : P.RoomJob r) : Prop :=
  alternate (P.nativeRank (M.words r) (M.Q.roomEnd P st r (u,false)))
    (P.nativeRank (M.words r) (M.Q.roomEnd P st r (u,true)))
    (P.nativeRank (M.words r) (M.Q.roomEnd P st r (v,false)))
    (P.nativeRank (M.words r) (M.Q.roomEnd P st r (v,true)))

theorem public_alt {r : ℕ} (u v : {t : P.Thread // r ∈ P.route t})
    (h : M.rawAlt st r (.inl u) (.inl v)) : M.address.Alt st r u.val v.val :=
  ⟨u.property,v.property,h⟩

private theorem private_row {r s : ℕ} (u : {p : P.PrivateJob // r = P.privateRoom p})
    (v : P.RoomJob s) (h : P.jobEdge r (.inr u) = P.jobEdge s v) : r = s := by
  rcases v with v|v
  · exact (P.private_thread_ne u.val v.val (congrArg Subtype.val h)).elim
  · have H := P.privateEdge_inj (a₁:=u.val) (a₂:=v.val) h
    exact u.property.trans ((congrArg P.privateRoom H).trans v.property.symm)

/-- Global owner equality forces the same face for any ordered pair
of crossing jobs, regardless of how its two keys are locally ordered. -/
theorem equal_row (hg : M.address.Good st)
    {r s : ℕ} {a b : P.RoomJob r} {c d : P.RoomJob s}
    (hr : M.rawAlt st r a b) (hs : M.rawAlt st s c d)
    (hne : P.jobEdge r a ≠ P.jobEdge r b)
    (h₁ : P.jobEdge r a = P.jobEdge s c)
    (h₂ : P.jobEdge r b = P.jobEdge s d) : r = s := by
  rcases a with a|a
  · rcases b with b|b
    · rcases c with c|c
      · rcases d with d|d
        · have e : a.val = c.val := P.edge_inj (congrArg Subtype.val h₁)
          have f : b.val = d.val := P.edge_inj (congrArg Subtype.val h₂)
          have g : a.val ≠ b.val := fun h =>
            hne (congrArg (fun t => P.jobEdge r (.inl t)) (Subtype.ext h))
          apply hg a.val b.val g r s (M.public_alt st a b hr)
          rw [e,f]
          exact M.public_alt st c d hs
        · exact (private_row (P:=P) d (.inl b) h₂.symm).symm
      · exact (private_row (P:=P) c (.inl a) h₁.symm).symm
    · exact private_row (P:=P) b d h₂
  · exact private_row (P:=P) a c h₁

variable [Fintype E]

theorem job_alt (r : Fin M.B.fs.length) (i j : (M.input st r).Key) :
    (M.input st r).alternates i j ↔ M.rawAlt st r.val (M.jobAt st r i) (M.jobAt st r j) := by
  unfold rawAlt words
  rw [List.getElem?_eq_getElem r.isLt]
  exact M.Q.alt_by_index P st r.val _ _ _ _ i j

theorem flip_alt (r : Fin M.B.fs.length) {i j : (M.input st r).Key}
    (h : (M.input st r).alternates i j) : (M.input st r).alternates j i :=
  ((M.input st r).clashes_iff _ _).mp
    ((M.input st r).board.clashes_symm (((M.input st r).clashes_iff _ _).mpr h))

def source (r : Fin M.B.fs.length) (i : (M.input st r).Key) : E :=
  (P.jobEdge r.val (M.jobAt st r i)).val

theorem source_inj (r : Fin M.B.fs.length) : Function.Injective (M.source st r) :=
  fun _ _ h => (M.jobAt st r).injective (P.jobEdge_inj r.val (Subtype.ext h))

theorem source_row (hg : M.address.Good st)
    {r s : Fin M.B.fs.length} {a b : (M.input st r).Key} {c d : (M.input st s).Key}
    (hr : (M.input st r).alternates a b) (hs : (M.input st s).alternates c d)
    (hne : a ≠ b)
    (h₁ : M.source st r a = M.source st s c)
    (h₂ : M.source st r b = M.source st s d) : r = s :=
  Fin.ext (M.equal_row st hg ((M.job_alt st r a b).mp hr) ((M.job_alt st s c d).mp hs)
    (fun h => hne ((M.jobAt st r).injective (P.jobEdge_inj r.val h)))
    (Subtype.ext h₁) (Subtype.ext h₂))

#print axioms source_row
end
end Kuratowski.OnePart.Plan.Mounted
