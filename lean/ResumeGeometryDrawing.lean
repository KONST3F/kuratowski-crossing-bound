import ResumeGeometryCensus

/-! Compile a locally colour-labelled Euler-2 rotation into a weighted
polygonal drawing of the original graph. The proof compares the two
counts of every cut and then prunes auxiliary or closed strands. -/

namespace Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger
open BoundaryCodes.Matching BoundaryCodes.Matching.Inverse
open PL PL.FragmentRecovery
open Classical
noncomputable section

variable {α V₁ E₁ V B E : Type} [DecidableEq α] {m : ℕ}
variable {H : Graph V₁ E₁} {F₁ : Finset E₁} {fs : FaceBook α} {tree chords : List (α×α)}
variable {D : GraphDarts H F₁ fs tree chords}
variable {L : TaggedVertices D V B m} (Q : EulerBook fs tree chords)
variable {G : Graph V E} {F : Finset E} (J : Ledger L G F)


variable (hL : H.Loopless)

def row (e : F) (c : Label (Ordinary V B) m → ℕ) (u : Frag F₁ m) : ℕ :=
  if J.own Q u = some e then
    c ((field (L:=L) Q hL).begin u) + c ((field (L:=L) Q hL).finish u)
  else 0

def inner (e : F) (c : Label (Ordinary V B) m → ℕ) (k : Fin m) :=
  ∑ b : Bool, J.row Q hL e c (.inr (k,b))

theorem diagonal_charge (k : Fin m) (e : F) (c : Label (Ordinary V B) m → ℕ) :
    ((D.word (L.crossing k)).map (charge J.colour e (L.eval Q c))).sum =
      J.inner Q hL e c k := by
  rw [← ((L.mouth_perm Q k).map _).sum_eq,inner,Fintype.sum_bool]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,charge,
    L.eval_eq Q c (L.reads_mouth Q k _),Nat.add_zero]
  let g (j : Fin 4) := if J.colourAt Q k j = some e then c (.inr (k,j)) else 0
  change g 0 + (g 3 + (g 2 + g 1)) =
    (if J.colourAt Q k 1 = some e then c (.inr (k,1)) + c (.inr (k,3)) else 0) +
    (if J.colourAt Q k 0 = some e then c (.inr (k,0)) + c (.inr (k,2)) else 0)
  have he : J.colourAt Q k 2 = J.colourAt Q k 0 := (J.opposite Q k 0).symm
  have ho : J.colourAt Q k 3 = J.colourAt Q k 1 := (J.opposite Q k 1).symm
  simp only [g,he,ho]
  split <;> split <;> omega

theorem original_allowed (v : V) (e : F) (u : Frag F₁ m)
    (hu : (field (L:=L) Q hL).opened.Incident u (originalLabel v))
    (he : J.own Q u = some e) : G.Incident e.val v := by
  have hx := J.accepts_at Q hL u _ hu
  rw [he] at hx
  obtain ⟨a,ha,ha'⟩ := hx
  have h : 1 ≤ hits F J.colour e (D.word (L.normal (.inl v))) :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) 1
      (List.mem_map.mpr ⟨a,ha,ite_eq_left ha'⟩)
  rw [J.original] at h
  by_contra hn
  have h1 := (not_or.mp hn).1
  have h2 := (not_or.mp hn).2
  simp [h1,h2] at h

theorem joint_mono (x : Label (Ordinary V B) m)
    (hx : ∀ v, originalLabel v ≠ x) (u t : Frag F₁ m)
    (hu : (field (L:=L) Q hL).opened.Incident u x)
    (ht : (field (L:=L) Q hL).opened.Incident t x) : J.own Q u = J.own Q t := by
  have a := J.accepts_at Q hL u _ hu
  have b := J.accepts_at Q hL t _ ht
  rcases x with (v|b')|⟨k,j⟩
  · exact (hx v rfl).elim
  · obtain ⟨f,h⟩ := J.bend b'
    have hh (g : Option F) (hg : J.accepts Q (.inl (.inr b')) g) : g = f := by
      obtain ⟨d,hd,hd'⟩ := hg
      have hh : g ∈ (D.word (L.normal (.inr b'))).map J.colour := List.mem_map.mpr ⟨d,hd,hd'⟩
      rw [h] at hh
      simpa using hh
    exact (hh _ a).trans (hh _ b).symm
  · exact Eq.trans (Eq.symm a) b

variable [Fintype V] [Fintype B]

theorem balance (e : F) (c : Label (Ordinary V B) m → ℕ) :
    (∑ u, J.row Q hL e c u) % 2 =
      (c (originalLabel (G.ends e.val).1) + c (originalLabel (G.ends e.val).2)) % 2 := by
  let r := charge J.colour e (L.eval Q c)
  let original := c (originalLabel (G.ends e.val).1) + c (originalLabel (G.ends e.val).2)
  let bends := ∑ b : B, ((D.word (L.normal (.inr b))).map r).sum
  let turns := ∑ k : Fin m, J.inner Q hL e c k
  have hb : bends % 2 = 0 := by
    unfold bends r
    rw [Finset.sum_nat_mod]
    simp only [J.bend_charge Q,Finset.sum_const_zero,Nat.zero_mod]
  have he : (∑ t : F₁, J.row Q hL e c (.inl t)) = original + bends + turns := by
    unfold row
    rw [J.exterior Q hL,J.sum_words Q,J.original_charge Q]
    simp only [J.diagonal_charge Q hL]
    rfl
  rw [Fintype.sum_sum_type,he,Fintype.sum_prod_type]
  change (original + bends + turns + turns) % 2 = original % 2
  omega

def incidence : (field (L:=L) Q hL).Incidence G F where
  branch := ⟨originalLabel,fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  own := J.own Q
  proper k e hl hr := by
    change J.colourAt Q k 0 = some e at hl
    change J.colourAt Q k 1 = some e at hr
    rcases J.crossing_colours Q k with ⟨a,b⟩|⟨a,b⟩
    · exact J.distinct k e (a.symm.trans hl) (b.symm.trans hr)
    · exact J.distinct k e (b.symm.trans hr) (a.symm.trans hl)
  allowed u v e := J.original_allowed Q hL v e u
  mono := J.joint_mono Q hL
  balance := J.balance Q hL

variable (loop : G.Loopless)

def drawing : Drawing G F := (J.incidence Q hL).drawing loop

theorem weighted (w : E → ℕ) :
    (J.drawing Q hL loop).certificate.cost w ≤
      ∑ k, Pieces.ticket F w (J.a k) * Pieces.ticket F w (J.b k) := by
  refine le_trans ((J.incidence Q hL).weighted loop w) (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  change Pieces.ticket F w (J.colourAt Q k 0) * Pieces.ticket F w (J.colourAt Q k 1) = _
  rcases J.crossing_colours Q k with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.mul_comm]

include J Q hL loop in
theorem hasAtMost (w : E → ℕ) (N : ℕ)
    (h : (∑ k, Pieces.ticket F w (J.a k) * Pieces.ticket F w (J.b k)) ≤ N) :
    PL.HasAtMost G F w N :=
  ⟨J.drawing Q hL loop,le_trans (J.weighted Q hL loop w) h⟩

end
end Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger

#print axioms Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger.weighted
#print axioms Kuratowski.Rotation.PlanarizationSeed.TaggedVertices.Ledger.hasAtMost
