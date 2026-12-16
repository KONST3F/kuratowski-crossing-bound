
import DartContactCount

/-! Turn the actual emitted boundary into a verified two-contact certificate
for a cut face. No numbering of two slots is built into the theorem; both
the lower and upper bounds are proved. Distinct reserve positions express
the ordinary non-repeated cyclic boundary condition. -/
namespace Kuratowski.DartContactAssembly

open DartContactCount BoundaryEmitter ParabolaCut DartContact DartSignRun RoomSignGeometry DartInterior
variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Atom.isMark : Atom D E → Bool
  | .edge _ _ => false
  | .reserve _ _ => true

noncomputable def Atom.cutBit (g : AffineScalar E) : Atom D E → Bool
  | .edge _ e => e.midSign g
  | .reserve _ _ => false

theorem emitBoundary_append (g : AffineScalar E) (physical : D→Segment E) (l r : List D) :
    emitBoundary g physical (l++r)=emitBoundary g physical l ++ emitBoundary g physical r :=
  List.flatMap_append

theorem emitBoundary_last_snoc (g : AffineScalar E) (physical : D→Segment E)
    (l : List D) (a : D) :
    (emitBoundary g physical (l++[a])).getLast? = (emit g a (physical a)).getLast? := by
  rw [emitBoundary_append,List.getLast?_append]
  simp only [emitBoundary,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases h : (emit g a (physical a)).getLast? with
  | none => exact (emit_nonempty g a (physical a) (List.getLast?_eq_none_iff.mp h)).elim
  | some z => rfl

theorem emitBoundary_cyclic (g : AffineScalar E) (physical : D→Segment E) (w : List D)
    (h : Cyclic (fun a b => (physical a).finish=(physical b).start) w) :
    Cyclic (Near g) (emitBoundary g physical w) := by
  refine ⟨emitBoundary_chain g physical w h.chain,?_⟩
  intro x hx y hy
  cases w with
  | nil => simp [emitBoundary] at hx
  | cons a rs =>
    have HN : a::rs ≠ [] := by simp
    cases he : (a::rs).getLast? with
    | none => exact (HN (List.getLast?_eq_none_iff.mp he)).elim
    | some b =>
      have hw : ∃ l, a::rs=l++[b] := List.getLast?_eq_some_iff.mp he
      obtain ⟨l,hl⟩ := hw
      have hb₀ : b∈(a::rs).getLast? := he
      have ha₀ : a∈(a::rs).head? := rfl
      have hJoin := h.back b hb₀ a ha₀
      rw [hl,emitBoundary_last_snoc] at hx
      rw [emitBoundary_head_cons] at hy
      have hf := emit_last g b (physical b) x hx
      have hs := emit_head g a (physical a) y hy
      exact ⟨hf.trans (hJoin.trans hs.1.symm),fun _ hY => (hf.trans hJoin).symm ▸ hs.2 hY⟩

theorem emitted_parts_link_bits (g : AffineScalar E) (physical : D→Segment E) (w : List D)
    (hne : ∀ d∈w, g.value (physical d).start≠0 ∨ g.value (physical d).finish≠0)
    {x y : Atom D E} (hx : x∈emitBoundary g physical w) (hy : y∈emitBoundary g physical w)
    (h : Near g x y) (hX : Atom.isMark x=false) (hY : Atom.isMark y=false) :
    Atom.cutBit g x=Atom.cutBit g y := by
  cases x with
  | reserve => contradiction
  | edge a e =>
    cases y with
    | reserve => contradiction
    | edge b f =>
      have h0 := h.2 trivial trivial
      have heq : e.finish = f.start := h.1
      have h1 : g.value f.start ≠ 0 := heq ▸ h0
      have he := (emitted_boundary_valid g physical w hne).1 _ _ hx
      have hf := (emitted_boundary_valid g physical w hne).1 _ _ hy
      exact (e.mid_sign_from_end g he h0).trans
        ((congrArg (sign g) heq).trans (f.mid_sign_from_start g hf h1).symm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem marked_count_eq_reserve_count (w : List (Atom D E)) :
    (w.filter Atom.isMark).length=(w.filterMap Atom.reserve?).length := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [Atom.isMark,Atom.reserve?,List.filter_cons,List.filterMap_cons,ih]

def parameters (w : List (Atom D Plane)) : List ℝ := (w.filterMap Atom.reserve?).map Prod.fst

theorem parametrized_contacts_are_actual {H : ℝ} (p : Chord H) (physical : D→Segment Plane)
    (w : List D) (t : ℝ) (ht : t∈parameters (emitBoundary p.line physical w)) :
    ∃ d, Atom.reserve d (p.point t)∈emitBoundary p.line physical w := by
  obtain ⟨x,hx,hT⟩ := List.mem_map.mp ht
  obtain ⟨atom,ha,H⟩ := List.mem_filterMap.mp hx
  cases atom with
  | edge a e => contradiction
  | reserve a y =>
    have eq : y=x := Option.some.inj H
    subst y
    obtain ⟨d,hd,hx⟩ := List.mem_flatMap.mp ha
    have hz := emit_reserve_zero p.line d (physical d) hx
    have H := p.line_value x
    have E : x = p.point t := by
      apply Prod.ext
      · exact hT
      · change x.2 = (p.left+p.right)*t-p.left*p.right
        rw [← hT]
        linarith
    exact ⟨a,E ▸ ha⟩

theorem exactly_two_emitted_contacts {H : ℝ} (p : Chord H) (physical : D→Segment Plane)
    (w : List D) (hOld : Cyclic (fun a b => (physical a).finish=(physical b).start) w)
    (hne : ∀ d∈w, p.line.value (physical d).start≠0 ∨ p.line.value (physical d).finish≠0)
    (hDistinct : (parameters (emitBoundary p.line physical w)).Nodup) (sample : ℝ)
    (weakSupport : ∀ d∈w, ∀ t∈parameters (emitBoundary p.line physical w),
      0≤det ((physical d).finish-(physical d).start) (p.point t-(physical d).start))
    (strictSupport : ∀ d∈w, leftOf (physical d) (p.point sample))
    (a b : Atom D Plane) (ha : a∈emitBoundary p.line physical w)
    (hb : b∈emitBoundary p.line physical w) (hA : Atom.isMark a=false) (hB : Atom.isMark b=false)
    (hOpp : Atom.cutBit p.line a≠Atom.cutBit p.line b) :
    ((emitBoundary p.line physical w).filterMap Atom.reserve?).length=2 := by
  classical
  let old := emitBoundary p.line physical w
  let localRel := fun a b => a∈old ∧ b∈old ∧ Near p.line a b
  have hc : Cyclic (Near p.line) old := emitBoundary_cyclic p.line physical w hOld
  have hC : Cyclic localRel old := by
    refine ⟨?_,?_⟩
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      have hn := List.isChain_iff_getElem.mp hc.chain i hi
      exact ⟨List.getElem_mem _,List.getElem_mem _,hn⟩
    · intro u hu v hv
      have hu' : u∈old := by
        obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hu
        rw [hl]
        exact List.mem_append_right _ List.mem_cons_self
      have hv' : v∈old := by
        cases hE : old with
        | nil => simp [hE] at hv
        | cons a rs =>
          rw [hE] at hv
          exact List.mem_cons.mpr (Or.inl (by simpa using hv.symm))
      exact ⟨hu',hv',hc.back u hu v hv⟩
  have Hlower := two_markers_of_distinct_bits localRel Atom.isMark (Atom.cutBit p.line)
    old hC (fun a b h hA hB => emitted_parts_link_bits p.line physical w hne h.1 h.2.1 h.2.2 hA hB)
    ha hb hA hB hOpp
  let keys := parameters old
  let cmp := fun a b : ℝ => decide (a≤b)
  let ordered := keys.mergeSort cmp
  have hP : ordered.Perm keys := List.mergeSort_perm _ _
  have hN := hP.symm.nodup hDistinct
  have hWeak : ordered.Pairwise (· ≤ ·) := by
    simpa [ordered,cmp] using List.pairwise_mergeSort (le:=cmp)
      (fun a b c ha hb => by
        simp only [cmp,decide_eq_true_eq] at ha hb ⊢
        exact le_trans ha hb)
      (fun a b => by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; exact le_total a b) keys
  have hSort : ordered.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hWeak i j hi hj hij)
      (fun he => (ne_of_lt hij) ((List.Nodup.getElem_inj hN).mp he))
  have Hupper := at_most_two_emitted_parameters p physical w ordered hSort sample
    (fun t ht => parametrized_contacts_are_actual p physical w t (hP.mem_iff.mp ht))
    (fun d hd t ht => weakSupport d hd t (hP.mem_iff.mp ht)) strictSupport
  rw [hP.length_eq] at Hupper
  rw [marked_count_eq_reserve_count] at Hlower
  change (parameters old).length ≤ 2 at Hupper
  simp only [parameters,List.length_map] at Hupper
  exact le_antisymm Hupper Hlower

end Kuratowski.DartContactAssembly
#print axioms Kuratowski.DartContactAssembly.exactly_two_emitted_contacts
