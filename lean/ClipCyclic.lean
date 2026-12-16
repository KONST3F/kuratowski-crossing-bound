
import ClipRetain

/-! The two inserted chord pieces reconnect the actual physical path
boundaries. Before activation each reserve dart is stationary at its
geometric contact. After replacing the two stationary occurrences by
oppositely directed contacts along the chord, every output face retains
literal end-to-start incidence. -/
namespace Kuratowski.ClipCyclic

open DartSignRun ParabolaCut DartContactCount SignedRoom

variable {D S : Type}

def linked (phys : D→Segment Plane) (x y : D) : Prop :=
  (phys x).finish=(phys y).start

theorem chain_map_physical (old new : D→Segment Plane) (w : List D)
    (h : w.IsChain (linked old)) (hEq : ∀ d∈w, new d=old d) :
    w.IsChain (linked new) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have H := List.isChain_iff_getElem.mp h i hi
  simpa only [linked,hEq _ (List.getElem_mem _),hEq _ (List.getElem_mem _)] using H

theorem join_first (rel : D→D→Prop) (a r : D) (rs : List D)
    (hChain : (r::rs).IsChain rel) (hFirst : rel a r)
    (hLast : ∀ z∈(r::rs).getLast?, rel z a) :
    Cyclic rel (a::r::rs) := by
  refine ⟨List.isChain_cons_cons.mpr ⟨hFirst,hChain⟩,?_⟩
  intro x hx y hy
  have hy' : y=a := by simpa using hy.symm
  subst y
  have HX : x∈(r::rs).getLast? := by
    have H : (r::rs).getLast? = some ((r::rs).getLast?.getD a) := by
      cases hl : (r::rs).getLast? with
      | none => exact (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp hl)).elim
      | some z => rfl
    rw [List.getLast?_cons] at hx
    exact H ▸ hx
  exact hLast x HX

/-- Two genuine newly oriented segments of the chord replace the stationary
slots. No segment endpoint position is chosen by a face cycling lemma. -/
theorem cyclic_after_cut (old new : D→Segment Plane) (a b l r : D) (ls rs : List D)
    (hOld : Cyclic (linked old) (a::((l::ls) ++ b::r::rs)))
    (ha : (old a).start=(old a).finish) (hb : (old b).start=(old b).finish)
    (startA : (new a).start=(old a).start) (endA : (new a).finish=(old b).start)
    (startB : (new b).start=(old b).start) (endB : (new b).finish=(old a).start)
    (ordinary : ∀ d∈(l::ls)++(r::rs), new d=old d) :
    Cyclic (linked new) (a::r::rs) ∧ Cyclic (linked new) (b::l::ls) := by
  have H₁ := List.isChain_cons_cons.mp hOld.chain
  have hLfirst : linked old a l := H₁.1
  have hTail : ((l::ls)++(b::r::rs)).IsChain (linked old) := hOld.chain.tail
  have ⟨hL,hRight,linkLb⟩ := List.isChain_append.mp hTail
  have ⟨hBR,hR⟩ := List.isChain_cons_cons.mp hRight
  have hRClose (z : D) (hz : z∈(r::rs).getLast?) : linked old z a := by
    apply hOld.back z _ a rfl
    have H₀ : (r::rs).getLast? = some z := hz
    have H' : (a :: (l :: ls) ++ b :: r :: rs).getLast? = some z := by
      obtain ⟨k,hk⟩ := List.getLast?_eq_some_iff.mp H₀
      refine List.getLast?_eq_some_iff.mpr ⟨a :: ((l::ls) ++ b::k),?_⟩
      change a::((l::ls)++ b::(r::rs)) = (a::((l::ls)++b::k))++[z]
      simp only [hk,List.cons_append,List.append_assoc]
    exact H'
  have EO (d : D) (hd : d∈(l::ls).getLast?) : new d=old d := by
    obtain ⟨k,hk⟩ := List.getLast?_eq_some_iff.mp hd
    exact ordinary _ (List.mem_append_left _ (hk.symm ▸ List.mem_append_right _ List.mem_cons_self))
  have ER (d : D) (hd : d∈(r::rs).getLast?) : new d=old d := by
    obtain ⟨k,hk⟩ := List.getLast?_eq_some_iff.mp hd
    exact ordinary _ (List.mem_append_right _ (hk.symm ▸ List.mem_append_right _ List.mem_cons_self))
  constructor
  · apply join_first (linked new) a r rs (chain_map_physical old new _ hR
      (fun z hz => ordinary z (List.mem_append_right _ hz)))
    · unfold linked at hBR ⊢
      rw [endA,ordinary r (List.mem_append_right _ List.mem_cons_self),hb,hBR]
    · intro z hz
      unfold linked
      rw [ER z hz,startA]
      exact hRClose z hz
  · apply join_first (linked new) b l ls (chain_map_physical old new _ hL
      (fun z hz => ordinary z (List.mem_append_left _ hz)))
    · unfold linked at hLfirst ⊢
      rw [endB,ordinary l (List.mem_append_left _ List.mem_cons_self),ha,hLfirst]
    · intro z hz
      unfold linked
      rw [EO z hz,startB]
      exact linkLb z hz b rfl

theorem frontier_piece_end_is_vertex {D : Type} (phys : D→Segment Plane)
    (w : List D) (h : Cyclic (linked phys) w) (a : D) (ha : a∈w) :
    ∃ b∈w, (phys b).start=(phys a).finish := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ha
  cases r with
  | nil =>
    cases w with
    | nil => cases ha
    | cons b bs =>
      have hA : a∈(b::bs).getLast? := List.getLast?_eq_some_iff.mpr ⟨l,he⟩
      exact ⟨b,List.mem_cons_self,(h.back a hA b rfl).symm⟩
  | cons b bs =>
    have H := h.chain
    rw [he] at H
    have K := (List.isChain_append.mp H).2.1
    exact ⟨b,he.symm ▸ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      ((List.isChain_cons_cons.mp K).1).symm⟩

end Kuratowski.ClipCyclic

#print axioms Kuratowski.ClipCyclic.cyclic_after_cut
#print axioms Kuratowski.ClipCyclic.frontier_piece_end_is_vertex
