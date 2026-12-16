import Kuratowski.SupportBook
import Kuratowski.SpanningExtraction

/-! A connected spherical word system with local colours. Empty ink is
allowed both on auxiliary ribbons and at unpaired slots. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

structure Scene (α E : Type) [DecidableEq α] where
  W : FaceBook α
  ps : List (α×α)
  faces : FaceBook α
  ink : α → Option E
  clean : W.flatten.Nodup
  words : ∀ w ∈ W, w ≠ []
  live : W ≠ []
  fresh : (pairedDarts ps).Nodup
  fit : admissiblePairs W.flatten ps
  conn : SpanningExtraction.Connected W ps
  ne : ∀ f ∈ faces, f ≠ []
  arcs : (weave ps (faceArcs W)).Perm (faceArcs faces)
  euler : faces.length + W.length = ps.length + 2
  paired : ∀ p ∈ ps, ink p.1 = ink p.2
  covered : ∀ a ∈ W.flatten, ink a ≠ none → a ∈ pairedDarts ps

variable {α E : Type} [DecidableEq α]
def Scene.rows (S : Scene α E) := S.W.map (List.map S.ink)
def Scene.NoLoops (S : Scene α E) : Prop :=
  ∀ p ∈ S.ps, S.ink p.1 ≠ none → ¬ SameWord S.W p.1 p.2

abbrev Bag (E : Type) := FaceBook (Option E)
def Real (W : Bag E) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (_ : Infinite α) (S : Scene α E), S.rows.Perm W

variable {W U : Bag E}
theorem Real.perm (h : Real W) (p : W.Perm U) : Real U := by
  obtain ⟨A,d,i,S,r⟩ := h
  exact ⟨A,d,i,S,r.trans p⟩

def turn (p : Option E × Option E) := [p.1,p.2,p.1,p.2]
def bend (x : Option E) := [x,x]
def proper (p : Option E × Option E) : Prop := ∀ e, p.1 = some e → p.2 ≠ some e
def fee (w : E → ℕ) (p : Option E × Option E) := p.1.elim 0 w * p.2.elim 0 w
def tab (w : E → ℕ) (ts : List (Option E × Option E)) := (ts.map (fee w)).sum

end
end Kuratowski.Rotation.Painted

