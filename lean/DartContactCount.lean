
import DartContact

/-! If an actual oriented contour contains boundary points on both sides
of the new chord, its emit chain needs at least two separated reserve
slots. Combined with support, these are exactly its two contacts. -/
namespace Kuratowski.DartContactCount

variable {A : Type}

structure Cyclic (rel : A→A→Prop) (l : List A) : Prop where
  chain : l.IsChain rel
  back : ∀ a∈l.getLast?, ∀ b∈l.head?, rel a b

theorem Cyclic.rotate_after_one {rel : A→A→Prop} (l r : List A) (a : A)
    (h : Cyclic rel (l ++ a :: r)) : (r++l).IsChain rel := by
  have HC := List.isChain_append.mp h.chain
  have HR : r.IsChain rel := HC.2.1.tail
  apply HR.append HC.1
  intro u hu v hv
  have HP : u∈(l++a::r).getLast? := by
    rw [List.getLast?_append,List.getLast?_cons]
    have huE : r.getLast? = some u := hu
    simp [huE]
  have HQ : v∈(l++a::r).head? := by
    rw [List.head?_append]
    have hvE : l.head? = some v := hv
    simp [hvE]
  exact h.back u HP v HQ

variable {B : Type}

theorem chain_same_value (rel : A→A→Prop) (val : A→B) (l : List A)
    (h : l.IsChain rel) (hV : ∀ a b, a∈l → b∈l → rel a b → val a=val b)
    {a b : A} (ha : a∈l) (hb : b∈l) : val a=val b := by
  have main (r : A) (rest : List A) (H : (r::rest).IsChain rel)
      (K : ∀ a b, a∈r::rest → b∈r::rest → rel a b → val a=val b) :
      ∀ a∈r::rest, val a=val r := by
    induction rest generalizing r with
    | nil =>
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rfl
    | cons t ts ih =>
      have ⟨hl,hr⟩ := List.isChain_cons_cons.mp H
      intro a ha
      obtain (rfl | ha) := List.mem_cons.mp ha
      · rfl
      · exact (ih t hr (fun a b ha hb h => K a b
          (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) h) a ha).trans
          (K r t List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hl).symm
  cases l with
  | nil => cases ha
  | cons r rs => exact (main r rs h hV a ha).trans (main r rs h hV b hb).symm

/-- Two distinct bits around a cyclic chain force at least two markers if
adjacency among ordinary slots always keeps the bit. Only the marker count
is inferred, not any assumption about old/new face parity. -/
theorem two_markers_of_distinct_bits (rel : A→A→Prop) (isMarker : A→Bool)
    (value : A→B) (w : List A) (hC : Cyclic rel w)
    (hLink : ∀ a b, rel a b → isMarker a=false → isMarker b=false → value a=value b)
    {a b : A} (ha : a∈w) (hb : b∈w) (hA : isMarker a=false) (hB : isMarker b=false)
    (hne : value a≠value b) :
    2≤(w.filter isMarker).length := by
  by_cases H : ∃ m∈w,isMarker m=true
  · obtain ⟨m,hm,hM⟩ := H
    obtain ⟨l,r,hW⟩ := List.mem_iff_append.mp hm
    rw [hW,List.filter_append,List.filter_cons,hM]
    simp only [eq_self,ite_true,List.length_append,List.length_cons]
    by_cases hL : (l.filter isMarker).length=0
    · by_cases hR : (r.filter isMarker).length=0
      · exfalso
        have hN (d : A) (hd : d∈r++l) : isMarker d=false := by
          have hL' := List.length_eq_zero_iff.mp hL
          have hR' := List.length_eq_zero_iff.mp hR
          by_cases hD : isMarker d=true
          · obtain (hr | hl) := List.mem_append.mp hd
            · have he := List.mem_filter.mpr ⟨hr,hD⟩
              rw [hR'] at he
              exact False.elim (List.not_mem_nil he)
            · have he := List.mem_filter.mpr ⟨hl,hD⟩
              rw [hL'] at he
              exact False.elim (List.not_mem_nil he)
          · cases h : isMarker d
            · rfl
            · exact False.elim (hD h)
        have hA' : a∈r++l := by
          rw [hW] at ha
          obtain (h | hm) := List.mem_append.mp ha
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ ((List.mem_cons.mp hm).resolve_left (fun hm => by
              rw [hm,hM] at hA
              contradiction))
        have hB' : b∈r++l := by
          rw [hW] at hb
          obtain (h | hm) := List.mem_append.mp hb
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ ((List.mem_cons.mp hm).resolve_left (fun hm => by
              rw [hm,hM] at hB
              contradiction))
        exact hne (chain_same_value rel value _ (Cyclic.rotate_after_one l r m (hW ▸ hC))
          (fun d c hd hc hr => hLink _ _ hr (hN d hd) (hN c hc)) hA' hB')
      · omega
    · omega
  · have hFalse (d : A) (hd : d∈w) : isMarker d=false := by
      cases h : isMarker d
      · rfl
      · exact False.elim (H ⟨d,hd,h⟩)
    exact (hne (chain_same_value rel value w hC.chain
      (fun x y hx hy hr => hLink _ _ hr (hFalse x hx) (hFalse y hy)) ha hb)).elim

end Kuratowski.DartContactCount

#print axioms Kuratowski.DartContactCount.two_markers_of_distinct_bits
