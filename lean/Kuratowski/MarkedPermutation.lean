import Kuratowski.MarkedRename
import Mathlib.Logic.Equiv.Fintype

/-! Transporting physical carrier predicates along automorphisms. -/
namespace Kuratowski.OnePart
open Classical CoreBridges FiniteWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {k : Kind}

theorem incident_iff (A : Aut k) (i : k.Edge) (b : k.Vertex) :
    k.graph.Incident (A.e i) (A.v b) ↔ k.graph.Incident i b := by
  unfold Graph.Incident
  rcases A.respects i with h|h
  · rw [h]; simp only [Equiv.apply_eq_iff_eq]
  · rw [h]; simp only [Equiv.apply_eq_iff_eq,or_comm]

def meet {k : Kind} (i j : k.Edge) := ∃ x, k.graph.Incident i x ∧ k.graph.Incident j x

theorem meet_iff (A : Aut k) (i j : k.Edge) : meet (A.e i) (A.e j) ↔ meet i j := by
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨b,rfl⟩ := A.v.surjective x
    exact ⟨b,(incident_iff A i b).mp hx,(incident_iff A j b).mp hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨A.v x,(incident_iff A i x).mpr hx,(incident_iff A j x).mpr hy⟩

theorem perm2 {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (ab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin n), p ⟨0,by omega⟩ = a ∧ p ⟨1,by omega⟩ = b := by
  let f : Fin 2 → Fin n := fun i => ⟨i.val,by omega⟩
  let g : Fin 2 → Fin n := ![a,b]
  have hg : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,ab,ab.symm]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g (fun _ _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv) hg
  exact ⟨p,hp 0,hp 1⟩

theorem perm3 (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ p : Equiv.Perm (Fin 5), p 0 = a ∧ p 1 = b ∧ p 2 = c := by
  let f : Fin 3 → Fin 5 := fun i => ⟨i.val,by omega⟩
  let g : Fin 3 → Fin 5 := ![a,b,c]
  have hg : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g (fun _ _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv) hg
  exact ⟨p,hp 0,hp 1,hp 2⟩

theorem perm4 (a b c d : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ p : Equiv.Perm (Fin 5), p 0 = a ∧ p 1 = b ∧ p 2 = c ∧ p 3 = d := by
  let f : Fin 4 → Fin 5 := fun i => ⟨i.val,by omega⟩
  let g : Fin 4 → Fin 5 := ![a,b,c,d]
  have hg : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g (fun _ _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv) hg
  exact ⟨p,hp 0,hp 1,hp 2,hp 3⟩

#print axioms incident_iff
#print axioms perm4
end
end Kuratowski.OnePart
