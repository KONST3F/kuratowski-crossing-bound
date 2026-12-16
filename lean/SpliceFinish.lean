import SpliceOrder
import Kuratowski.SeamRender
import Kuratowski.SeamMove
import SeamDeloop

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section

def Deloop : Prop :=
  ∀ {A : Type} (P : Bag A), Real P →
    ∃ (α : Type) (d : DecidableEq α) (S : @Scene α A d) (bs : List (Option A)),
      S.NoLoops ∧ S.rows.Perm (P ++ bs.map bend)

theorem incidences_eq_count {A : Type} [DecidableEq A] (e : A) (u : List (Option A)) :
    incidences e u = u.count (some e) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold incidences at *
    rw [List.map_cons,List.sum_cons,ih,List.count_cons,Nat.add_comm]
    by_cases h : a = some e <;> simp [h]

theorem proper_strip {A : Type} (p : Option (Option A) × Option (Option A))
    (h : proper p) : proper (Prod.map stripGuide stripGuide p) := by
  rcases p with ⟨x,y⟩
  rcases x with _| (_|x) <;> rcases y with _| (_|y) <;> simp [proper,stripGuide] at h ⊢
  exact h

theorem strip_shapes {A : Type} (N : List (List (Option (Option A))))
    (bs : List (Option (Option A))) (ts : List (Option (Option A) × Option (Option A)))
    (h : Real (N ++ bs.map bend ++ ts.map turn)) :
    Real (N.map (List.map stripGuide) ++ (bs.map stripGuide).map bend ++
      (ts.map (Prod.map stripGuide stripGuide)).map turn) := by
  have H := h.reink stripGuide rfl
  simp only [List.map_append,List.map_map] at *
  convert H using 3 <;> rfl

variable {V E : Type} {G : Graph V E} (Z : TwoPole G) (w : E → ℕ) {p q kl kr : ℕ}

theorem render_splice [Fintype V] (deloop : Deloop)
    (hs : Touch G (Z.left∪Z.right) Z.s) (ht : Touch G (Z.left∪Z.right) Z.t)
    (L : PreparedSide G Z.left (Z.left∪Z.right) Z.s Z.t w q kl)
    (R : PreparedSide G Z.right (Z.left∪Z.right) Z.s Z.t w p kr)
    (c bs : List (Option (Option (SumEdges Z))))
    (ts : List (Option (Option (SumEdges Z)) × Option (Option (SumEdges Z))))
    (hc : ∃ n, c.Perm (List.replicate n none ++ (L.b++R.b)))
    (hp : ∀ t ∈ ts, proper t)
    (hk : tab (fun x : Option (SumEdges Z) => x.elim (min p q) (fun y => w y.val)) ts ≤ kl+kr)
    (hr : Real (c::(midRows Z w L R ++ bs.map bend ++ ts.map turn))) :
    bookDevice G (Z.left∪Z.right) w (kl+kr) := by
  let G' := native G (Z.left∪Z.right)
  let N := Finset.univ.toList.map (rowTogether Z w L R c)
  let atV := fun v : Vert G (Z.left∪Z.right) => (rowTogether Z w L R c v).map stripGuide
  let B := bs.map stripGuide
  let T := ts.map (Prod.map stripGuide stripGuide)
  have ho : (c :: midRows Z w L R).Perm N := renders_order Z w hs ht L R c
  have hr' : Real (N ++ bs.map bend ++ ts.map turn) := by
    change Real (((c::midRows Z w L R) ++ bs.map bend) ++ ts.map turn) at hr
    exact hr.perm ((ho.append (List.Perm.refl _)).append (List.Perm.refl _))
  have tr : Real (Finset.univ.toList.map atV ++ B.map bend ++ T.map turn) := by
    simpa only [N,atV,B,T,List.map_map,Function.comp_def] using strip_shapes N bs ts hr'
  obtain ⟨α,d,S,eb,hn,perm⟩ := deloop _ tr
  let : DecidableEq α := d
  have pp : S.rows.Perm ((Finset.univ.toList.map atV ++ (B++eb).map bend) ++ T.map turn) := by
    refine perm.trans ?_
    apply Multiset.coe_eq_coe.mp
    simp only [List.map_append, ← Multiset.coe_add]
    abel
  let dV : DecidableEq (Vert G (Z.left∪Z.right)) := Classical.decEq _
  let dE : DecidableEq (SumEdges Z) := Classical.decEq _
  have ends (v) (e : SumEdges Z) :
      @List.count (Option (SumEdges Z)) (@instBEqOption _ (@instBEqOfDecidableEq _ dE)) (some e) (atV v) =
        (@ite ℕ ((G'.ends e).1=v) (dV _ _) 1 0) +
        (@ite ℕ ((G'.ends e).2=v) (dV _ _) 1 0) := by
    refine (@incidences_eq_count _ dE e (atV v)).symm.trans ((render_incidence Z w L R c hc v e).trans ?_)
    by_cases h₁ : (G'.ends e).1=v <;> by_cases h₂ : (G'.ends e).2=v <;> simp [endsCount,G',h₁,h₂]
  have proper_T (x) (hx : x∈T) : proper x := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact proper_strip t (hp t ht)
  obtain ⟨D,hD⟩ := @Scene.render α _ _ d _ S _ dV dE hn G' atV (B++eb) T pp ends proper_T
  refine ⟨D,?_⟩
  rw [hD]
  exact (tab_stripGuide w (min p q) ts).trans hk

theorem splice_of_primitives (move : Move) (deloop : Deloop) : Splice bookDevice := by
  intro V E _ _ G hG Z w _ _ hsL _ htL _ p q _ _ _ hp _ hq kl kr bL bR
  obtain ⟨D₁,k₁⟩ := bL
  obtain ⟨D₂,k₂⟩ := bR
  obtain ⟨L⟩ := prepared_of_decorated Z.s Z.t Z.distinct Finset.subset_union_left w q kl D₁ k₁
  obtain ⟨R⟩ := prepared_of_decorated Z.s Z.t Z.distinct Finset.subset_union_right w p kr D₂ k₂
  obtain ⟨c,bs,ts,hc,hts,hprice,hreal⟩ := realMove Z w hG move L R hp hq
  exact render_splice Z w deloop ((touch_union_iff G _ _ _).mpr (.inl hsL))
    ((touch_union_iff G _ _ _).mpr (.inl htL)) L R c bs ts hc hts hprice hreal

theorem splice_book : Splice bookDevice := splice_of_primitives @move @deloop

#print axioms splice_of_primitives
#print axioms splice_book
end
end Kuratowski.Rotation.Painted
