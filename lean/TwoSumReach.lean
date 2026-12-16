import TwoSumNativeDrawing

namespace Kuratowski.Rotation.TwoSum
open SpanningExtraction
open scoped Classical
noncomputable section

/-- Plain graph connectivity: every step uses a real native edge. -/
def FullReach {V E : Type} (G : Graph V E) (x y : V) : Prop :=
  Relation.EqvGen (fun x y => ∃ e,G.Joins e x y) x y

theorem reach_map {V E V' E' : Type} {G : Graph V E} {G' : Graph V' E'}
    (v : V→V') (e : E→E') (hJ : ∀ {i a b},G.Joins i a b → G'.Joins (e i) (v a) (v b))
    {x y : V} (h : FullReach G x y) : FullReach G' (v x) (v y) := by
  induction h with
  | rel a b h =>
    obtain ⟨i,hi⟩ := h
    exact .rel _ _ ⟨e i,hJ hi⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem reach_to_all {V E : Type} [Fintype E] {G : Graph V E} (es : List (Finset.univ : Finset E))
    (hE : ∀ e : (Finset.univ : Finset E),e∈es) {x y : V} (h : FullReach G x y) :
    VertexReach G es x y := by
  induction h with
  | rel a b h =>
    obtain ⟨i,hi⟩ := h
    exact .rel _ _ ⟨⟨i,Finset.mem_univ _⟩,hE _,hi⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
variable {G : Graph (Bool⊕A) E} {H : Graph (Bool⊕B) F}

omit [Fintype A] [Fintype B] [Fintype E] [Fintype F] in
theorem reach_weld (hL : ∀ a b,FullReach G a b) (hR : ∀ a b,FullReach H a b) :
    ∀ a b,FullReach (graph G H) a b := by
  have left (a b : Bool⊕A) : FullReach (graph G H) (leftVertex a) (leftVertex b) :=
    reach_map leftVertex Sum.inl (fun h => h.imp
      (congrArg (Prod.map leftVertex leftVertex)) (congrArg (Prod.map leftVertex leftVertex))) (hL a b)
  have right (a b : Bool⊕B) : FullReach (graph G H) (rightVertex a) (rightVertex b) :=
    reach_map rightVertex Sum.inr (fun h => h.imp
      (congrArg (Prod.map rightVertex rightVertex)) (congrArg (Prod.map rightVertex rightVertex))) (hR a b)
  have hp (a : SumVert A B) : FullReach (graph G H) a (.inl false) := by
    rcases a with b|(a|b)
    · exact left (.inl b) (.inl false)
    · exact left (.inr a) (.inl false)
    · exact right (.inr b) (.inl false)
  exact fun a b => Relation.EqvGen.trans _ _ _ (hp a) (Relation.EqvGen.symm _ _ (hp b))

theorem drawing_from_sides (L : Side G) (R : Side H)
    (hG : G.Loopless) (hH : H.Loopless)
    (hL : ∀ a b,FullReach G a b) (hR : ∀ a b,FullReach H a b) :
    ∃ P : PL.Drawing (graph G H) Finset.univ,P.crossings=0 :=
  drawing L R hG hH (fun a b => reach_to_all _ (fun e => Finset.mem_toList.mpr (Finset.mem_univ e))
    (reach_weld hL hR a b))

#print axioms reach_weld
#print axioms drawing_from_sides
end
end Kuratowski.Rotation.TwoSum
