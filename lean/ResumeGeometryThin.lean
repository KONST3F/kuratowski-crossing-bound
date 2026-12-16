import Kuratowski.SupportDrawing
import Kuratowski.Sew
import PLRealWeights

/-! The thin surgery and ambient extension keep the ordered crossing
pairs. In particular these operations do not round any real weights. -/

namespace Kuratowski.PL.Drawing

theorem realCost_events {V E : Type*} {G : Graph V E} {F : Finset E}
    (D : Drawing G F) (w : E → ℝ) :
    D.realCost w = (D.certificate.events.map (fun p => w p.1 * w p.2)).sum := by
  simp [certificate, List.map_ofFn, List.sum_ofFn, realCost, eventPair]

end Kuratowski.PL.Drawing

namespace Kuratowski.SupportCuts
open Classical PL
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E}

/-- A single union, before choosing weights, preserves the sum exactly. -/
theorem thin_real_exact [Finite V] {A B : Finset E}
    (hd : Disjoint A B) (hu : Thin G A B) (D : Drawing G A) (T : Drawing G B) :
    ∃ R : Drawing G (A ∪ B), ∀ w : E → ℝ, R.realCost w = D.realCost w + T.realCost w := by
  obtain ⟨R,hR⟩ := Sew.thin_union D T hd hu
  exact ⟨R, fun w => by simp [Drawing.realCost_events, hR]⟩

theorem real_thin [Fintype V] [Fintype E] (_hG : G.Loopless) (A B : Finset E)
    (hd : Disjoint A B) (hu : Thin G A B) (w : E → ℝ) (_hw : ∀ e∈A∪B,1≤w e)
    (D : Drawing G A) (T : Drawing G B) :
    ∃ R : Drawing G (A ∪ B), R.realCost w ≤ D.realCost w + T.realCost w := by
  obtain ⟨R,hR⟩ := thin_real_exact hd hu D T
  exact ⟨R, (hR w).le⟩

theorem ambient_real [Fintype V] (D : Drawing (native G F) Finset.univ) :
    ∃ d : Drawing G F, ∀ w : E → ℝ, d.realCost w = D.realCost (fun e => w e.val) := by
  obtain ⟨p,hp,havoid⟩ := extendPlace D
  let C : CurveSystem G F :=
    { place := p
      arc := fun e => D.curves.arc (activeName e)
      begin_at := fun e => (D.curves.begin_at (activeName e)).trans
        (hp ((native G F).ends e).1).symm
      end_at := fun e => (D.curves.end_at (activeName e)).trans
        (hp ((native G F).ends e).2).symm
      avoid_vertices := havoid }
  let crossing : Fin D.crossings → C.Crossing := fun i =>
    { first := (D.event i).first.val
      second := (D.event i).second.val
      distinct := fun h => (D.event i).distinct (Subtype.ext h)
      location := (D.event i).location
      proper := (D.event i).proper }
  let D' : Drawing G F :=
    { curves := C
      all_meetings_proper := fun e f h x he hf =>
        D.all_meetings_proper (activeName e) (activeName f) (activeName_ne h) x he hf
      no_triple := fun e f g h₁ h₂ h₃ x he hf =>
        D.no_triple (activeName e) (activeName f) (activeName g)
          (activeName_ne h₁) (activeName_ne h₂) (activeName_ne h₃) x he hf
      crossings := D.crossings
      event := crossing
      no_duplicates := D.no_duplicates
      all_recorded := by
        intro e f hef x hx
        obtain ⟨i,hi,h⟩ := D.all_recorded _ _ (activeName_ne hef) x hx
        exact ⟨i,hi,h.imp
          (fun H => ⟨congrArg Subtype.val H.1,congrArg Subtype.val H.2⟩)
          (fun H => ⟨congrArg Subtype.val H.1,congrArg Subtype.val H.2⟩)⟩ }
  exact ⟨D', fun _ => rfl⟩

#print axioms real_thin
#print axioms ambient_real
end
end Kuratowski.SupportCuts
