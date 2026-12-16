import SplicePorts

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
open scoped BigOperators
noncomputable section
variable {V E : Type}

def originalEdge (S : Finset E) (x : S) : augmented S :=
  ⟨some x.val,by simp [augmented,someEmbedding,x.property]⟩

theorem side_colours {G : Graph V E} (s t : V) {S U : Finset E} (hs : S ⊆ U)
    (D : Decorated (native (G.addVirtual s t) (augmented S)) Finset.univ)
    (v : Vert (G.addVirtual s t) (augmented S)) (e : U) :
    incidences (some e) ((normalRow D v).map (Option.map (sourcePaint hs))) =
      if e.val∈S then endsCount G v.val e.val else 0 := by
  by_cases he : e.val ∈ S
  · rw [ite_eq_left he]
    let x : S := ⟨e.val,he⟩
    let i : ↥(Finset.univ : Finset (↥(augmented S))) := ⟨originalEdge S x,Finset.mem_univ _⟩
    have hk : sourcePaint hs i = some e :=
      paintEdge_some hs (originalEdge S x) x rfl
    rw [← hk,incidences_map]
    have K := normalRow_incidence D v i
    change incidences i (normalRow D v) = endsCount (native (G.addVirtual s t) (augmented S)) v i.val at K
    rw [native_incidence] at K
    exact K
  · rw [ite_eq_right he]
    apply incidences_missing
    intro i hi
    exact he (paintEdge_real_supported hs i.val e hi)

theorem side_guide {G : Graph V E} (s t : V) {S U : Finset E} (hs : S ⊆ U)
    (D : Decorated (native (G.addVirtual s t) (augmented S)) Finset.univ)
    (v : Vert (G.addVirtual s t) (augmented S)) :
    incidences none ((normalRow D v).map (Option.map (sourcePaint hs))) =
      (if s = v.val then 1 else 0) + (if t = v.val then 1 else 0) := by
  have hh : sourcePaint hs (virtNative S) = none := rfl
  rw [← hh,incidences_map]
  exact pole_incidence s t S D v

theorem remove_guide_count {A : Type} (e : A) (a b : List (Option (Option A)))
    (h : a.Perm (some none::b)) :
    incidences (some e) b = incidences (some e) a := by
  rw [incidences_perm (some e) h]
  simp [incidences]

theorem side_star {G : Graph V E} {S U : Finset E} (hs : S ⊆ U) (x : V)
    (u : List (Option (Option U))) (hG : G.Loopless) (w : E → ℕ)
    (h0 : some none ∉ u)
    (he : ∀ e : U, incidences (some e) u = if e.val ∈ S then endsCount G x e.val else 0)
    (p : ℕ) :
    rowCost (fun e => e.elim p (fun y => w y.val)) u = starWeight G S w x := by
  have H (v : List (Option (Option U))) (hh : some none ∉ v) :
      rowCost (fun e => e.elim p (fun y => w y.val)) v = rowCost (fun y : U => w y.val) (v.map stripGuide) := by
    induction v with
    | nil => simp [rowCost]
    | cons a v ih =>
      have hi := ih (fun q => hh (List.mem_cons_of_mem _ q))
      rcases a with _| (_|x)
      · simpa [stripGuide] using hi
      · exact (hh (List.mem_cons_self ..)).elim
      · simp only [rowCost,List.map_cons,List.sum_cons, Option.elim_some,stripGuide] at *
        rw [hi]
  rw [H _ h0, rowCost_sum]
  classical
  have h (e : U) : incidences e (u.map stripGuide) = (if e.val ∈ S ∧ G.Incident e.val x then 1 else 0) := by
    rw [stripGuide_incidence, he e]
    by_cases hm : e.val ∈ S
    · have h' := endsCount_indicator hG x e.val
      simpa [hm] using h'
    · simp [hm]
  simp only [h,ite_mul,one_mul,zero_mul]
  rw [starWeight, Finset.sum_filter]
  calc
    (∑ e : U, if e.val ∈ S ∧ G.Incident e.val x then w e.val else 0) =
        ∑ a ∈ U, if a ∈ S ∧ G.Incident a x then w a else 0 := by
      have hh : (Finset.univ : Finset U) = U.attach := by ext a; simp
      rw [hh]
      exact Finset.sum_attach U (fun a : E => if a ∈ S ∧ G.Incident a x then w a else (0 : ℕ))
    _ = ∑ a ∈ U, if a ∈ S then (if G.Incident a x then w a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ S <;> simp [ha]
    _ = ∑ a ∈ U.filter (fun a => a ∈ S), if G.Incident a x then w a else 0 :=
      (Finset.sum_filter _ _).symm
    _ = _ := by
      congr 1
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hh => ⟨hs hh,hh⟩⟩

end
end Kuratowski.Rotation.Painted
