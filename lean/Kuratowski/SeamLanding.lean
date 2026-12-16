import Kuratowski.SeamSlide

/-! Classify the other end of the ribbon which has just been contracted.
This is occurrence-based: two rows or two ports may have identical ink. -/
namespace Kuratowski.Rotation.Painted.Surgery
open Classical
noncomputable section
variable {E : Type}

def rest (g : E) (B : List (Option E)) (P : Bag E)
    (bs : List (Option E)) (ts : List (Option E × Option E)) : Bag E :=
  (some g :: B) :: (P ++ bs.map bend ++ ts.map turn)

inductive Landing (w : E → ℕ) (g : E) (B : List (Option E)) (P : Bag E)
    (bs : List (Option E)) (ts : List (Option E × Option E))
    (W : List (Option E)) (U : Bag E) : Prop
  | finish (shape : W = B) (order : U.Perm (P ++ bs.map bend ++ ts.map turn))
  | elbow (ds : List (Option E)) (pb : bs.Perm (some g :: ds))
      (shape : W = [some g]) (order : U.Perm (rest g B P ds ts))
  | node (x : Option E) (p : Option E × Option E) (us : List (Option E × Option E))
      (pt : ts.Perm (p :: us)) (hne : x ≠ some g) (cost : fee w p = x.elim 0 w * w g)
      (shape : W = [x, some g, x]) (order : U.Perm (rest g B P bs us))

private theorem hitBend (g : E) (x : Option E) (L D : List (Option E))
    (h : L ++ some g :: D = bend x) : x = some g ∧ D ++ L = [some g] := by
  rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
  · simp [bend] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp [bend] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp [bend] at h

private theorem hitTurn (w : E → ℕ) (g : E) (p : Option E × Option E)
    (L D : List (Option E)) (hp : proper p)
    (h : L ++ some g :: D = turn p) :
    ∃ x : Option E, x ≠ some g ∧ fee w p = x.elim 0 w * w g ∧ D ++ L = [x, some g, x] := by
  obtain ⟨x,y⟩ := p
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, L⟩⟩⟩⟩
  · simp [turn] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨y, hp g rfl, Nat.mul_comm _ _, rfl⟩
  · simp [turn] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_, fun e => hp g e rfl, rfl, rfl⟩
  · simp [turn] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨_, hp g rfl, Nat.mul_comm _ _, rfl⟩
  · simp [turn] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact ⟨_, fun e => hp g e rfl, rfl, rfl⟩
  · simp [turn] at h

private theorem extract {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ t, l.Perm (x :: t) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨s ++ t, List.perm_middle⟩

theorem landing (w : E → ℕ) (g : E) (B : List (Option E)) (P : Bag E)
    (bs : List (Option E)) (ts : List (Option E × Option E))
    (L D : List (Option E)) (U : Bag E) (hb : some g ∉ B) (hq : some g ∉ P.flatten)
    (prop : ∀ p ∈ ts, proper p)
    (pr : (rest g B P bs ts).Perm ((L ++ some g :: D) :: U)) :
    Landing w g B P bs ts (D ++ L) U := by
  have hm := pr.mem_iff.mpr (List.mem_cons_self (a := (L ++ some g :: D)) (l := U))
  simp only [rest, List.mem_cons, List.mem_append] at hm
  rcases hm with he | (he | hbs) | hts
  · rcases L with _ | ⟨x,L⟩
    · simp only [List.nil_append, List.cons.injEq, true_and] at he
      subst D
      exact .finish (List.append_nil _) pr.cons_inv.symm
    · simp only [List.cons_append, List.cons.injEq] at he
      exact False.elim (hb (he.2 ▸ (by simp : some g ∈ L ++ some g :: D)))
  · exact False.elim (hq (List.mem_flatten.mpr ⟨_, he, by simp⟩))
  · obtain ⟨x,hx,he⟩ := List.mem_map.mp hbs
    obtain ⟨rfl,sh⟩ := hitBend g x L D he.symm
    obtain ⟨ds,pb⟩ := extract hx
    refine .elbow ds pb sh ?_
    have a := ((pb.map bend).append_right (ts.map turn)).append_left P
    simp only [List.map_cons, List.cons_append, ← List.append_assoc] at a
    have q := (a.trans List.perm_middle).cons (some g :: B)
    have r := q.trans (List.Perm.swap _ _ _)
    rw [he] at r
    simpa only [rest, List.append_assoc] using (pr.symm.trans r).cons_inv
  · obtain ⟨p,hp,he⟩ := List.mem_map.mp hts
    obtain ⟨x,hx,c,sh⟩ := hitTurn w g p L D (prop p hp) he.symm
    obtain ⟨us,pt⟩ := extract hp
    refine .node x p us pt hx c sh ?_
    have a := (pt.map turn).append_left (P ++ bs.map bend)
    simp only [List.map_cons] at a
    have q := (a.trans List.perm_middle).cons (some g :: B)
    have r := q.trans (List.Perm.swap _ _ _)
    rw [he] at r
    exact (pr.symm.trans r).cons_inv

end
end Kuratowski.Rotation.Painted.Surgery
