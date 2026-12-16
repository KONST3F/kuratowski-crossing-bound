import Kuratowski.SupportTransfer
import ResumeGeometryDrawing

/-! A concrete representation admitted by block induction: finite
spherical rotation, owners, and local turns. It is not necessary to
supply traversals of the edge fragments or a PL drawing. -/
namespace Kuratowski.SupportCuts
open Classical Rotation Rotation.PlanarizationSeed PL PL.FragmentRecovery CoreBridges
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

structure Decorated (G : Graph V E) (F : Finset E) where
  α : Type
  deq : DecidableEq α
  V₁ : Type
  E₁ : Type
  B : Type
  finiteB : Fintype B
  m : ℕ
  H : Graph V₁ E₁
  hH : H.Loopless
  F₁ : Finset E₁
  fs : FaceBook α
  tree : List (α × α)
  chords : List (α × α)
  book : @EulerBook α deq fs tree chords
  darts : GraphDarts H F₁ fs tree chords
  tags : TaggedVertices darts V B m
  read : tags.Ledger G F

namespace Decorated
variable (D : Decorated G F)

def bill (w : E→ℕ) : ℕ :=
  ∑ k, Pieces.ticket F w (D.read.a k) * Pieces.ticket F w (D.read.b k)

def drawing [Fintype V] (hG : G.Loopless) : Drawing G F :=
  let _ := D.deq
  let _ := D.finiteB
  D.read.drawing D.book D.hH hG

theorem cost_le [Fintype V] (hG : G.Loopless) (w : E→ℕ) :
    (D.drawing hG).certificate.cost w ≤ D.bill w := by
  let _ := D.deq
  let _ := D.finiteB
  exact D.read.weighted D.book D.hH hG w

theorem planar (h : D.m = 0) (w : E→ℕ) : D.bill w = 0 := by
  have : IsEmpty (Fin D.m) := ⟨fun i => (Nat.not_lt_zero i.val) (h ▸ i.isLt)⟩
  exact Finset.sum_of_isEmpty _

end Decorated

/-- At intermediate blocks only incident vertices receive words. -/
def bookDevice (G : Graph V E) (F : Finset E) (w : E → ℕ) (k : ℕ) : Prop :=
  ∃ D : Decorated (native G F) Finset.univ, D.bill (fun e => w e.val) ≤ k

theorem book_increases : Increases bookDevice := by
  rintro V E _ _ G F w k k' ⟨D,hD⟩ h
  exact ⟨D,hD.trans h⟩

theorem native_loopless (hG : G.Loopless) (F : Finset E) : (native G F).Loopless :=
  fun e h => hG e.val (congrArg Subtype.val h)

theorem book_decode : Decode bookDevice := by
  rintro V E _ _ G F hG _ _ w _ k ⟨D,hD⟩
  obtain ⟨d,_,he⟩ := ambient_drawing (D.drawing (native_loopless hG F))
  exact ⟨d,(he w).trans_le ((D.cost_le _ _).trans hD)⟩

def ZeroBook : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.IsSimple →
    ConnectedAfterTwo G Finset.univ → 2 ≤ Fintype.card V → (∀ S, ¬IsKuratowski G S) →
    ∃ D : Decorated G Finset.univ, D.m = 0

def MarkedBook : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), G.IsSimple →
    ConnectedAfterTwo G Finset.univ → ∀ k : Kind, Subdivision k.graph G →
    ∃ D : Decorated G Finset.univ, ∀ w : E→ℕ, (∀ e,1≤w e) → D.bill w ≤ weightedCount G w Finset.univ

theorem marked_of_book (m : MarkedBook) : SimpleMarked := by
  intro V E _ _ G hG hc k X
  obtain ⟨D,hD⟩ := m G hG hc k X
  exact ⟨D.drawing hG.1,fun w hw => (D.cost_le _ _).trans (hD w hw)⟩

theorem generate_book (z : ZeroBook) (m : MarkedBook) : Generate bookDevice := by
  intro V E _ _ G F hG hn _ hs hc w hw
  have simple := native_simple hG hs
  have conn := native_connected hc
  by_cases h : ∀ S, ¬IsKuratowski (native G F) S
  · have size : 2 ≤ Fintype.card (Vert G F) := by
      obtain ⟨e,he⟩ := hn
      let x : F := ⟨e,he⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr
        ⟨⟨_,_,simple.1 x⟩⟩
    obtain ⟨D,hD⟩ := z _ simple conn size h
    exact ⟨D,(D.planar hD _).trans_le (Nat.zero_le _)⟩
  push Not at h
  obtain ⟨_,k,X,_⟩ := h
  obtain ⟨D,hD⟩ := m _ simple conn k X
  exact ⟨D,(hD (fun e => w e.val) (fun e => hw e.val e.property)).trans (native_mass_le G F w)⟩

theorem book_transfer (z : ZeroBook) (m : MarkedBook) (exp : Expand bookDevice)
    (join : Splice bookDevice) (sew : ThinSurgery)
    [Fintype V] [Fintype E] (G : Graph V E) (hG : G.Loopless) (F : Finset E) :
    WeightedBound G F :=
  device_transfer (P:=@bookDevice) book_increases (generate_book z m) exp join book_decode sew G hG F

#print axioms Decorated.cost_le
#print axioms book_decode
#print axioms generate_book
#print axioms book_transfer
end
end Kuratowski.SupportCuts
