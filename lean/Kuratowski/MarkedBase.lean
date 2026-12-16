import Kuratowski.MarkedPayment
import Kuratowski.MarkedOrder
import ModeIIContacts

/-! Obtain an actual labelled base in one of the three drawings. In
particular, assigning the two chords in Mode I to sides 04 and 13 needs
no prior choice of the right subdivision. -/
namespace Kuratowski.OnePart
open Classical CoreBridges ModeII FiniteWitness Six
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}

def reserved (Y : Subdivision Kind.K33.graph G) (e : E) : Prop :=
  G.Joins e (Y.branch (left 0)) (Y.branch (left 2)) ∨
  G.Joins e (Y.branch (right 0)) (Y.branch (right 1))

abbrev ident3 : ModeII.Order := Function.Embedding.refl (Fin 3)

def BaseCase : {k : Kind} → Mode k → Subdivision k.graph G → Finset E → Prop
  | _, .cube, _, _ => True
  | _, .hex, Y, F => NoNativeK5 G F ∧ ∀ e∈F, TrueChord Y e → reserved Y e
  | _, .triangle, Y, F =>
      NoNativeK5 G F ∧ Nonempty (TwoChords Y F false ident3 ident3)

structure Base (G : Graph V E) (F : Finset E) (k : Kind) where
  D : Subdivision k.graph G
  M : Mode k
  inside : D.edges ⊆ F
  normal : Shortcut.Normal D F
  shape : BaseCase M D F

def chord : {k : Kind} → Subdivision k.graph G → E → Prop
  | .K5, _ => fun _ => False
  | .K33, Y => TrueChord Y

theorem chord_outside {X : Subdivision k.graph G} {e : E} (h : chord X e) :
    e ∉ X.edges ∧ OnCore X (G.ends e).1 ∧ OnCore X (G.ends e).2 := by
  cases k
  · exact False.elim h
  · exact ⟨trueChord_not_old X h,trueChord_endpoints X h⟩

theorem base_extra_mark (D : Base G F k) (hG : G.IsSimple) (e : E)
    (he : e∈pieceEdges D.D F (chord D.D) (.baseExtra e)) :
    MarkOf D.D (G.ends e).1 ∨ MarkOf D.D (G.ends e).2 := by
  obtain ⟨eF,h⟩ := (mem_piece _ _ _ _ _).mp he
  obtain ⟨_,ho,hx,hy,hc⟩ := (own_baseExtra_iff _ _ _ _ _).mp h
  rcases (on_iff_branch_or_mark _ _).mp hx with ⟨a,ha⟩|hm
  · rcases (on_iff_branch_or_mark _ _).mp hy with ⟨b,hb⟩|hm
    · have hJ : Shortcut.Nodal D.D e := ⟨a,b,.inl (Prod.ext ha.symm hb.symm)⟩
      cases k
      · exact (ho (Shortcut.normal_K5_nodes_old F D.D hG D.normal eF hJ)).elim
      · exact (hc ((Shortcut.normal_K33_nodal_new F D.D hG D.normal eF hJ).mp ho)).elim
    · exact .inr hm
  · exact .inl hm

private theorem reserveOne (Y : Subdivision Kind.K33.graph G) (F : Finset E)
    (o : Bool) (x y : Fin 3) (hne : x ≠ y) (h : (classChords Y F o).card ≤ 1) :
    ∃ p : Equiv.Perm (Fin 3), ∀ e ∈ classChords Y F o,
      G.Joins e (Y.branch (sameNode o (p x))) (Y.branch (sameNode o (p y))) := by
  by_cases hn : (classChords Y F o).Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨c,rfl⟩ := mem_classChords.mp he
    obtain ⟨p,hp₀,hp₁⟩ := perm2 (by decide : 2≤3) x y hne
    obtain ⟨q,hq₀,hq₁⟩ := perm2 (by decide : 2≤3) c.p c.q c.distinct
    refine ⟨p.symm.trans q,?_⟩
    intro f hf
    have e₀ : (p.symm.trans q) x = c.p := by
      rw [Equiv.trans_apply,← hp₀,Equiv.symm_apply_apply,hq₀]
    have e₁ : (p.symm.trans q) y = c.q := by
      rw [Equiv.trans_apply,← hp₁,Equiv.symm_apply_apply,hq₁]
    rw [e₀,e₁,Finset.card_le_one.mp h f hf _ he]
    exact c.joins
  exact ⟨Equiv.refl _,fun e he => (hn ⟨e,he⟩).elim⟩

private def complete (p : ModeII.Order) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective,rfl⟩)

private theorem ordered (Y : Subdivision Kind.K33.graph G) {o : Bool} {a d : ModeII.Order}
    (C : TwoChords Y F o a d) :
    Nonempty (TwoChords (Shortcut.normalized ((Aut.six (complete a) (complete d) o).on Y) F)
      F false ident3 ident3) := by
  cases o <;> exact ⟨⟨C.e₀,C.e₁,C.active₀,C.active₁,C.joins₀,C.joins₁⟩⟩

theorem prepare_six (Y : Subdivision Kind.K33.graph G) (hG : G.IsSimple) (hY : Y.edges⊆F)
    (h5 : NoNativeK5 G F) : Nonempty (Base G F .K33) := by
  rcases exact_chord_regime hG hY h5 with ⟨h₀,h₁⟩|⟨o,a,d,⟨C⟩,_⟩
  · obtain ⟨p,hp⟩ := reserveOne Y F false 0 2 (by decide) h₀
    obtain ⟨q,hq⟩ := reserveOne Y F true 0 1 (by decide) h₁
    let A := Aut.six p q false
    have sub : (A.on Y).edges⊆F := by rwa [A.edges]
    refine ⟨⟨Shortcut.normalized (A.on Y) F,.hex,Shortcut.normalized_subset _ _ sub,
      Shortcut.normalized_normal _ _ hG,h5,?_⟩⟩
    intro e he hc
    obtain ⟨i,j,hij,hi|hj⟩ := hc
    · exact .inl (hp e (mem_classChords.mpr
        ⟨⟨e,p i,p j,fun h => hij (p.injective h),he,hi⟩,rfl⟩))
    · exact .inr (hq e (mem_classChords.mpr
        ⟨⟨e,q i,q j,fun h => hij (q.injective h),he,hj⟩,rfl⟩))
  · let A := Aut.six (complete a) (complete d) o
    have sub : (A.on Y).edges⊆F := by rwa [A.edges]
    exact ⟨⟨Shortcut.normalized (A.on Y) F,.triangle,Shortcut.normalized_subset _ _ sub,
      Shortcut.normalized_normal _ _ hG,h5,ordered Y C⟩⟩

theorem prepare_base (X : Subdivision k.graph G) (hG : G.IsSimple) (hX : X.edges⊆F) :
    ∃ l : Kind, Nonempty (Base G F l) := by
  by_cases h5 : NoNativeK5 G F
  · cases k
    · exact (h5 ⟨X,hX⟩).elim
    · exact ⟨.K33,prepare_six X hG hX h5⟩
  unfold NoNativeK5 at h5
  obtain ⟨Y,hY⟩ := not_not.mp h5
  exact ⟨.K5,⟨⟨Shortcut.normalized Y F,.cube,Shortcut.normalized_subset _ _ hY,
    Shortcut.normalized_normal _ _ hG,trivial⟩⟩⟩

#print axioms prepare_base
#print axioms base_extra_mark
end
end Kuratowski.OnePart
