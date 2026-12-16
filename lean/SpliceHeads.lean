import SpliceVertices
import SeamBasic
import Kuratowski.SeamMap

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
noncomputable section

theorem two_heads {A : Type} (e : A) (u v : List (Option A)) (P : Bag A)
    (h : Real (u::v::P)) (hu : incidences e u = 1) (hv : incidences e v = 1) :
    ∃ a b, Real ((some e::a)::(some e::b)::P) ∧ u.Perm (some e::a) ∧
      v.Perm (some e::b) ∧ some e ∉ a ∧ some e ∉ b := by
  obtain ⟨a,ha,pa,h0⟩ := real_head Real.rotate e u (v::P) h hu
  obtain ⟨b,hb,pb,h1⟩ := real_head Real.rotate e v ((some e::a)::P)
    (ha.perm (List.Perm.swap _ _ _)) hv
  exact ⟨a,b,hb.perm (List.Perm.swap _ _ _),pa,pb,h0,h1⟩

theorem proper_relabel {A B : Type} (f : A ↪ B) (p : Option A × Option A) (hp : proper p) :
    proper (Prod.map (Option.map f) (Option.map f) p) := by
  rcases p with ⟨a,b⟩
  rcases a with _|a <;> rcases b with _|b
  · intro e h
    cases h
  · intro e h
    cases h
  · intro e h h'
    cases h'
  · intro e h h'
    have h₁ : f a = e := Option.some.inj h
    have h₂ : f b = e := Option.some.inj h'
    have h₃ : b = a := f.injective (h₂.trans h₁.symm)
    exact hp a rfl (congrArg some h₃)

theorem tab_relabel {A B : Type} (f : A → B) (w : B → ℕ)
    (ts : List (Option A × Option A)) :
    tab w (ts.map (Prod.map (Option.map f) (Option.map f))) = tab (w ∘ f) ts := by
  simp only [tab,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> rfl

theorem labelled_reink {A B : Type} (f : A → B) (N : List (List (Option A)))
    (bs : List (Option A)) (ts : List (Option A × Option A))
    (h : Real (N ++ bs.map bend ++ ts.map turn)) :
    Real (N.map (List.map (Option.map f)) ++ (bs.map (Option.map f)).map bend ++
      (ts.map (Prod.map (Option.map f) (Option.map f))).map turn) := by
  have H := h.reink (Option.map f) rfl
  simp only [List.map_append,List.map_map] at *
  convert H using 3 <;> rfl

end
end Kuratowski.Rotation.Painted
