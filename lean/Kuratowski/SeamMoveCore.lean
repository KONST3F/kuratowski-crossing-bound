import Kuratowski.SeamLanding

/-! Follow a virtual port until the opposite pole is reached. The induction
removes one bend or one crossing at a time. Newly created crossings belong
to the frozen part of the picture, so they cannot increase the induction
parameter. The budget of each old crossing covers the entire slide. -/
namespace Kuratowski.Rotation.Painted.Surgery
open Classical
noncomputable section
variable {E : Type}

private theorem freeze (g : E) (B : List (Option E)) (P : Bag E)
    (bs : List (Option E)) (ts t : List (Option E × Option E)) :
    (t.map turn ++ rest g B P bs ts).Perm (rest g B (P ++ t.map turn) bs ts) := by
  unfold rest
  apply List.perm_middle.trans
  apply List.Perm.cons
  simp only [← List.append_assoc]
  exact ((List.perm_append_comm.append_right _).append_right _)

private theorem thaw (P : Bag E)
    (bs : List (Option E)) (ts t : List (Option E × Option E)) :
    (P ++ t.map turn ++ bs.map bend ++ ts.map turn).Perm
      (P ++ bs.map bend ++ (t ++ ts).map turn) := by
  rw [List.map_append]
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem finish_shape (A B : List (Option E)) :
    (none :: B ++ none :: A).Perm (List.replicate 2 none ++ (A ++ B)) := by
  apply List.Perm.cons
  apply List.perm_middle.trans
  exact List.Perm.cons _ List.perm_append_comm

private theorem more_shape (A B C : List (Option E)) (n : ℕ)
    (hc : C.Perm (List.replicate n none ++ ((none :: A ++ [none]) ++ B))) :
    C.Perm (List.replicate (n+2) none ++ (A ++ B)) := by
  rw [List.replicate_add, List.append_assoc]
  apply hc.trans
  apply List.Perm.append_left
  simp only [List.cons_append, List.append_assoc]
  exact List.Perm.cons _ List.perm_middle

private theorem padded_price (w : E → ℕ) (A : List (Option E)) :
    price w (none :: A ++ [none]) = price w A := by simp [price]

theorem push (s : Surgery E) (w : E → ℕ) (g : E) (A B : List (Option E))
    (P : Bag E) (bs : List (Option E)) (ts : List (Option E × Option E))
    (ha : some g ∉ A) (hb : some g ∉ B) (hq : some g ∉ P.flatten)
    (light : price w A ≤ w g) (prop : ∀ p ∈ ts, proper p)
    (h : Real ((some g :: A) :: rest g B P bs ts)) :
    ∃ (C ds : List (Option E)) (us : List (Option E × Option E)) (n : ℕ),
      C.Perm (List.replicate n none ++ (A ++ B)) ∧ (∀ p ∈ us, proper p) ∧
      tab w us ≤ tab w ts ∧ Real (C :: (P ++ ds.map bend ++ us.map turn)) := by
  generalize he : bs.length + ts.length = m
  induction m using Nat.strong_induction_on generalizing A P bs ts with
  | ind m ih =>
    obtain ⟨L, D, U, pr, h₁⟩ := s.contract g A _ ha h
    cases landing w g B P bs ts L D U hb hq prop pr with
    | finish shape order =>
      rw [shape] at h₁
      exact ⟨_, bs, ts, 2, finish_shape A B, prop, le_rfl, h₁.perm (order.cons _)⟩
    | elbow ds pb shape order =>
      rw [shape] at h₁
      have h₂ := Real.rotate [none] (some g :: none :: A) _ (h₁.perm (order.cons _))
      have ht : ds.length + ts.length < m := by
        have hbs := pb.length_eq
        simp only [List.length_cons] at hbs
        omega
      obtain ⟨C, ds', us, n, hc, hp, hn, hr⟩ :=
        ih _ ht (none :: A ++ [none]) P ds ts (by simp [ha]) hq
          (by rwa [padded_price]) prop (by simpa only [List.cons_append] using h₂) rfl
      exact ⟨C, ds', us, n+2, more_shape A B C n hc, hp, hn, hr⟩
    | node x p us pt hx cost shape order =>
      rw [shape] at h₁
      obtain ⟨t, ht, qt, ct, h₂⟩ := s.cross w g x A _ hx ha light (h₁.perm (order.cons _))
      have hs : bs.length + us.length < m := by
        have hts := pt.length_eq
        simp only [List.length_cons] at hts
        omega
      have pu : ∀ p ∈ us, proper p :=
        fun q hq => prop q (pt.mem_iff.mpr (List.mem_cons_of_mem _ hq))
      have h₃ := h₂.perm ((freeze g B P bs us t).cons _)
      obtain ⟨C,ds,us',n,hc,hp,hn,hr⟩ :=
        ih _ hs (none :: A ++ [none]) (P ++ t.map turn) bs us
          (by simp [ha]) (by simp [hq, qt]) (by rwa [padded_price]) pu (by simpa only [List.cons_append] using h₃) rfl
      refine ⟨C, ds, t ++ us', n+2, more_shape A B C n hc, ?_, ?_,
        hr.perm ((thaw P ds us' t).cons _)⟩
      · exact List.forall_mem_append.mpr ⟨ht, hp⟩
      · have hcost : tab w ts = fee w p + tab w us := by
          unfold tab
          rw [(pt.map (fee w)).sum_eq, List.map_cons, List.sum_cons]
        rw [tab_append, hcost, cost]
        exact Nat.add_le_add ct hn

theorem move (s : Surgery E) (w : E → ℕ) (g : E) (A B : List (Option E))
    (P : Bag E) (bs : List (Option E)) (ts : List (Option E × Option E))
    (quiet : ∀ x ∈ A ++ B ++ P.flatten, x ≠ some g)
    (light : (A.map (fun x => x.elim 0 w)).sum ≤ w g) (prop : ∀ p ∈ ts, proper p)
    (h : Real ((some g :: A) :: (some g :: B) :: (P ++ bs.map bend ++ ts.map turn))) :
    ∃ (C bs' : List (Option E)) (ts' : List (Option E × Option E)),
      C.Perm (List.replicate (C.length - (A ++ B).length) none ++ (A ++ B)) ∧
      (∀ p ∈ ts', proper p) ∧ tab w ts' ≤ tab w ts ∧
      Real (C :: (P ++ bs'.map bend ++ ts'.map turn)) := by
  have hn : some g ∉ A ++ B ++ P.flatten := fun h => quiet _ h rfl
  simp only [List.mem_append, not_or] at hn
  obtain ⟨C, ds, us, n, hc, hp, hm, hr⟩ :=
    s.push w g A B P bs ts hn.1.1 hn.1.2 hn.2 light prop h
  refine ⟨C, ds, us, ?_, hp, hm, hr⟩
  have hl := hc.length_eq
  rw [List.length_append, List.length_replicate] at hl
  rwa [show C.length - (A ++ B).length = n by omega]

end
end Kuratowski.Rotation.Painted.Surgery
#print axioms Kuratowski.Rotation.Painted.Surgery.move
