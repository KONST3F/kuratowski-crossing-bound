import ResumeGeometryReceipt
import Kuratowski.MarkedPlan

/-! A connected slotted core on its actual marked vertices. `J`
indexes the old and corridor crossings. Every real unpaired socket
is either the root of one component tree or an exposed slot in `S`. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation PlanarizationSeed Sweep
noncomputable section

variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V]

structure Ground (P : Plan G F k) (J α S : Type) [DecidableEq α] where
  vs : FaceBook α
  fs : FaceBook α
  ps : List (α × α)
  clean : vs.flatten.Nodup
  live : ∀ u ∈ vs, u ≠ []
  faces : ∀ u ∈ fs, u ≠ []
  connected : SpanningExtraction.Connected vs ps
  distinct : (pairedDarts ps).Nodup
  present : ∀ x ∈ pairedDarts ps, x ∈ vs.flatten
  trace : (weave ps (faceArcs vs)).Perm (faceArcs fs)
  euler : fs.length + vs.length = ps.length + 2
  owner : α → V ⊕ J
  colour : α → Option F
  attached : ∀ p ∈ ps, owner p.1 ≠ owner p.2 ∧ colour p.1 = colour p.2
  mouth : On P.D → List α
  joints : J → List α
  nodes : List (On P.D)
  records : List J
  complete : ∀ v, v ∈ nodes
  allJ : ∀ j, j ∈ records
  census : vs.Perm (nodes.map mouth ++ records.map joints)
  seated : ∀ v, ∀ a ∈ mouth v, owner a = .inl v.val
  jointseat : ∀ j, ∀ a ∈ joints j, owner a = .inr j
  hits : ∀ (v : On P.D) (e : F), TaggedVertices.hits F colour e (mouth v) =
    (if (G.ends e.val).1 = v.val then 1 else 0) + (if (G.ends e.val).2 = v.val then 1 else 0)
  turns : ∀ j, Alternating F colour (joints j)
  anchor : P.Com → α
  slot : S → α
  anchors_unique : Function.Injective anchor
  slots_unique : Function.Injective slot
  apart : ∀ c s, anchor c ≠ slot s
  anchored : ∀ c, anchor c ∈ mouth (P.a c).label
  paid : ∀ c, colour (anchor c) = some (P.a c).edge
  unpaid : ∀ c, anchor c ∉ pairedDarts ps
  opened : ∀ s, slot s ∈ vs.flatten
  exposed : ∀ s, slot s ∉ pairedDarts ps
  occupied : ∀ a ∈ vs.flatten, colour a ≠ none →
    a ∈ pairedDarts ps ∨ (∃ c, anchor c = a) ∨ ∃ s, slot s = a

end
end Kuratowski.OnePart.Plan
