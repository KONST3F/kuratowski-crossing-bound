import SplicePaint

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section

variable {V E : Type}

def dropUniv {A : Type} [Fintype A] : ↥(Finset.univ : Finset A) ↪ A :=
  Function.Embedding.subtype (fun a => a ∈ (Finset.univ : Finset A))

def sourcePaint {S U : Finset E} (h : S ⊆ U) :
    ↥(Finset.univ : Finset (↥(augmented S))) ↪ Option U :=
  dropUniv.trans (paintEdge h)

theorem native_incidence {G : Graph V E} {F : Finset E}
    (v : Vert G F) (e : F) :
    endsCount (native G F) v e = endsCount G v.val e.val := by
  simp only [endsCount,native]
  congr 1 <;> congr 1 <;> exact propext Subtype.ext_iff

theorem incidence_indicator {G : Graph V E} (x : V) (e : E)
    (h : ¬ G.Incident e x) : endsCount G x e = 0 := by
  have ha : (G.ends e).1 ≠ x := fun q => h (.inl q)
  have hb : (G.ends e).2 ≠ x := fun q => h (.inr q)
  simp [endsCount,ha,hb]

theorem out_of_support_is_zero {G : Graph V E} {F : Finset E} (v : V)
    (hv : ¬ Touch G F v) (e : F) : endsCount G v e.val = 0 :=
  incidence_indicator v e.val (fun q => hv ⟨e.val,e.property,q⟩)

theorem splice_row {G : Graph V E} (Z : TwoPole G) (x : V)
    (a b c : List (Option (Option (↥(Z.left ∪ Z.right)))))
    (ha : ∀ e : ↥(Z.left ∪ Z.right), incidences (some e) a =
      if e.val∈Z.left then endsCount G x e.val else 0)
    (hb : ∀ e : ↥(Z.left ∪ Z.right), incidences (some e) b =
      if e.val∈Z.right then endsCount G x e.val else 0)
    (h : ∃ n, c.Perm (List.replicate n none ++ (a++b))) :
    IncidenceRow G (Z.left∪Z.right) x (c.map stripGuide) := by
  obtain ⟨n,h⟩ := h
  intro e
  rw [stripGuide_incidence, incidences_merge (some e) n h, ha e, hb e]
  exact incidence_split G Z x e

/-- The non-virtual entries in a native edge-terminal row are unchanged
in price when gluing lowers the virtual ticket. -/
theorem fee_guide_le {F : Finset E} (w : E → ℕ) {p q : ℕ} (h : p ≤ q)
    (ts : List (Option (Option F) × Option (Option F))) :
    tab (fun x => x.elim p (fun e => w e.val)) ts ≤
      tab (fun x => x.elim q (fun e => w e.val)) ts := by
  apply tab_mono
  intro a
  cases a <;> simp [h]

theorem tab_stripGuide {F : Finset E} (w : E → ℕ) (p : ℕ)
    (ts : List (Option (Option F) × Option (Option F))) :
    tab (fun e : F => w e.val) (ts.map (Prod.map stripGuide stripGuide)) ≤
      tab (fun e => e.elim p (fun x => w x.val)) ts := by
  induction ts with
  | nil => simp [tab]
  | cons a ts ih =>
    change fee (fun e : F => w e.val) (Prod.map stripGuide stripGuide a) +
      tab (fun e : F => w e.val) _ ≤ fee (fun e => e.elim p (fun x => w x.val)) a + _
    have help (x : Option (Option F)) :
        (stripGuide x).elim 0 (fun e => w e.val) ≤
          x.elim 0 (fun e => e.elim p (fun v => w v.val)) := by
      rcases x with _| (_|x) <;> simp [stripGuide]
    exact Nat.add_le_add (Nat.mul_le_mul (help a.1) (help a.2)) ih

end
end Kuratowski.Rotation.Painted
