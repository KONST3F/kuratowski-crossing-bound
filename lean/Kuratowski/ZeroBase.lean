import Kuratowski.ZeroStep

/-! Initial spherical books. The deletion hypothesis forces completeness
through order four, so only three concrete finite rotations are needed. -/
namespace Kuratowski.Zero
open Rotation
noncomputable section

def SmallBook (n : ℕ) : Prop :=
  ∃ W F : FaceBook (Fin n × Fin n), Raw W F ∧ W.length=n ∧
    ∀ d : Fin n × Fin n,d∈W.flatten ↔ d.1≠d.2

theorem two_book : SmallBook 2 := by
  refine ⟨[[(0,1)],[(1,0)]],[[(0,1),(1,0)]],?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem three_book : SmallBook 3 := by
  refine ⟨[[(0,1),(0,2)],[(1,0),(1,2)],[(2,0),(2,1)]],
    [[(0,1),(1,2),(2,0)],[(0,2),(2,1),(1,0)]],?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem four_book : SmallBook 4 := by
  refine ⟨[[(0,1),(0,2),(0,3)],[(1,0),(1,3),(1,2)],[(2,0),(2,1),(2,3)],[(3,0),(3,2),(3,1)]],
    [[(0,1),(1,3),(3,0)],[(0,2),(2,1),(1,0)],[(0,3),(3,2),(2,0)],[(1,2),(2,3),(3,1)]],?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

open scoped Classical
variable {V E : Type} [Fintype V] {G : Graph V E}

theorem complete_small (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : Fintype.card V≤4) (x y : V) : Adj G x y ↔ x≠y := by
  refine ⟨fun h => h.ne hG,?_⟩
  intro hn
  let X := (Finset.univ.erase x).erase y
  have hX : X.card<3 := by
    rw [show X=(Finset.univ.erase x).erase y from rfl,Finset.card_erase_of_mem
      (by simp [Ne.symm hn]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  rcases hc X hX x y (by simp [X]) (by simp [X]) with ⟨he,_⟩|⟨P,hP⟩
  · exact (hn he).elim
  · let i : Fin P.length := ⟨0,P.positive⟩
    have h := P.adjacent i
    have h0 : i.castSucc=0 := Fin.ext rfl
    rw [h0,P.first] at h
    have hh : Adj G x (P.vertex i.succ) := ⟨_,h⟩
    have hy : P.vertex i.succ = y := by
      by_contra hy
      exact hP _ (Finset.mem_erase.mpr ⟨hy,Finset.mem_erase.mpr
        ⟨Ne.symm (hh.ne hG),Finset.mem_univ _⟩⟩)
    rwa [hy] at hh

theorem small_sphere [Fintype E] (hG : G.IsSimple) (hc : UnitRouting.Stage.DeletionThree G)
    (h2 : 2≤Fintype.card V) (hV : Fintype.card V≤4) : Nonempty (Sphere G) := by
  have hb : SmallBook (Fintype.card V) := by
    rcases (by omega : Fintype.card V=2 ∨ Fintype.card V=3 ∨ Fintype.card V=4) with h|h|h
    · rw [h]; exact two_book
    · rw [h]; exact three_book
    · rw [h]; exact four_book
  obtain ⟨W,F,r,hw,hi⟩ := hb
  let e := (Fintype.equivFin V).symm
  have he := r.transport e.toEmbedding
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
  apply sphere_of_raw he hG (by simp [push,hw])
  · intro d
    rw [complete_small hG.1 hc hV,push_flat,List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact e.injective.ne ((hi _).mp hx)
    · intro hd
      exact ⟨(e.symm d.1,e.symm d.2),(hi _).mpr (e.symm.injective.ne hd),
        Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)⟩
  · intro v
    obtain ⟨w,hw⟩ := exists_ne v
    exact ⟨w,(complete_small hG.1 hc hV _ _).mpr (Ne.symm hw)⟩

#print axioms small_sphere
end
end Kuratowski.Zero
