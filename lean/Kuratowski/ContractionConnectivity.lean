import Kuratowski.SimpleContraction
import Kuratowski.ContractibleEdge

/-! The canonical simple quotient of a contractible edge is actually
three-connected after vertex deletion. Collapsed steps of a walk disappear;
all other steps use their genuine quotient edge. -/
namespace Kuratowski.SimpleContraction
open UnitRouting UnitRouting.Stage UnitRouting.Split
open scoped Classical
noncomputable section
universe u e
variable {V : Type u} {E : Type e} [LinearOrder V]
variable (G : Graph V E) {u v : V} (hne : u≠v)

private theorem projected_walk {X : Finset (Vertex v)} {a b : V} (w : UWalk G a b)
    (h : ∀ x∈w.vertices,collapse hne x∉X) :
    OutsideReach (graph G hne) X (collapse hne a) (collapse hne b) := by
  induction w with
  | nil a =>
    exact avoiding_walk _ (Or.inl ⟨rfl,h a (by simp [Walk.vertices])⟩)
  | cons e w ih =>
    let a := (oriented G).tail e
    let b := (oriented G).head e
    have hcA : collapse hne a∉X := h a (List.mem_cons_self ..)
    have hS (x : V) (hx : x∈w.vertices) : collapse hne x∉X :=
      h x (List.mem_cons_of_mem _ hx)
    have hB : collapse hne b∉X := hS b w.start_mem
    by_cases hEq : collapse hne a=collapse hne b
    · change OutsideReach (graph G hne) X (collapse hne a) _
      rw [hEq]
      exact ih hS
    · obtain ⟨j,hj⟩ := has_join G hne (arc_joins e) hEq
      apply OutsideReach.trans' _ ?_ (ih hS)
      refine ⟨edgeWalk (graph G hne) hj,?_⟩
      intro x hx
      rw [edgeWalk_vertices] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> assumption

private theorem projected_path {X : Finset (Vertex v)} {a b : V} (S : Finset V)
    (h : OutsideReach G S a b) (hS : ∀ x, x∉S → collapse hne x∉X) :
    ConnectsWithout (graph G hne) X (collapse hne a) (collapse hne b) := by
  obtain ⟨w,hw⟩ := h
  exact (projected_walk G hne w (fun x hx => hS x (hw x hx))).native _

private def outsideLift (X : Finset (Vertex v)) : Finset V :=
  X.map (Function.Embedding.subtype _)

omit [LinearOrder V] in
private theorem outsideLift_mem {X : Finset (Vertex v)} (x : Vertex v) :
    x.val∈outsideLift X ↔ x∈X := by
  rw [outsideLift,Finset.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    exact Subtype.ext he ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

private theorem avoid_outsideLift (X : Finset (Vertex v)) (h : pole hne∉X)
    (x : V) (hx : x∉outsideLift X) : collapse hne x∉X := by
  by_cases he : x=v
  · simpa [he] using h
  · have hh := outsideLift_mem (X:=X) ⟨x,he⟩
    exact fun hm => hx (hh.mpr (by simpa [collapse,he] using hm))

private theorem exists_small_cover (X : Finset (Vertex v)) (hX : X.card<3) (hp : pole hne∈X) :
    ∃ z, collapse hne z∈X ∧ X⊆{pole hne,collapse hne z} := by
  let L := X.erase (pole hne)
  have hc : L.card≤1 := by
    have hh := Finset.card_erase_of_mem hp
    change L.card=X.card-1 at hh
    omega
  by_cases hN : L.Nonempty
  · obtain ⟨a,ha⟩ := hN
    have haX := Finset.mem_of_mem_erase ha
    refine ⟨a.val,by simpa only [collapse_survivor] using haX,?_⟩
    intro b hb
    by_cases hB : b=pole hne
    · exact Finset.mem_insert.mpr (Or.inl hB)
    · have hL : b∈L := Finset.mem_erase.mpr ⟨hB,hb⟩
      have hb₀ : b=a := Finset.card_le_one.mp hc b hL a ha
      simp [collapse_survivor,hb₀]
  · have hE : L=∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    refine ⟨u,by simpa only [collapse_left] using hp,?_⟩
    intro b hb
    by_cases he : b=pole hne
    · simp [he]
    · have hh : b∈L := Finset.mem_erase.mpr ⟨he,hb⟩
      rw [hE] at hh
      simp at hh

/-- This discharges the exact native connectivity hypotheses of the
contracted, simple graph at every surviving pair. -/
theorem deletion_three_after_contract (e : E)
    (hd : (G.ends e).1≠(G.ends e).2)
    (hc : DeletionThree G) (hr : ContractionReady G e) :
    DeletionThree (graph G hd) := by
  intro X hX a b ha hb
  by_cases hx : pole hd∈X
  · obtain ⟨z,hz,hcover⟩ := exists_small_cover hd X hX hx
    let S := edgeTriple G e z
    have hS (x : V) : x∈S ↔ collapse hd x∈X := by
      constructor
      · intro h
        simp only [S,edgeTriple,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · simpa only [collapse_left] using hx
        · simpa only [collapse_right] using hx
        · exact hz
      · intro h
        rcases Finset.mem_insert.mp (hcover h) with h|h
        · have hh := (collapse_eq_at hd x).mp h
          simpa [S,edgeTriple] using (hh.imp_right (fun k => Or.inl k) :
            x=(G.ends e).1 ∨ x=(G.ends e).2 ∨ x=z)
        · have he := Finset.mem_singleton.mp h
          by_cases h1 : x=(G.ends e).2
          · simp [S,edgeTriple,h1]
          · by_cases h2 : z=(G.ends e).2
            · have hp : collapse hd x=pole hd := he.trans (by rw [h2,collapse_right])
              rcases (collapse_eq_at hd x).mp hp with h|h <;> simp [S,edgeTriple,h]
            · have hC := congrArg Subtype.val he
              rw [collapse_nonright hd h1,collapse_nonright hd h2] at hC
              simp [S,edgeTriple,hC]
    have ha' : a.val∉S := fun h => ha ((collapse_survivor hd a) ▸ (hS _).mp h)
    have hb' : b.val∉S := fun h => hb ((collapse_survivor hd b) ▸ (hS _).mp h)
    have H := projected_path G hd S (hr z a.val b.val ha' hb') (fun x hx h => hx ((hS x).mpr h))
    simpa only [collapse_survivor] using H
  · let S := outsideLift X
    have hX' : S.card<3 := by simpa [S,outsideLift] using hX
    have ha' : a.val∉S := fun h => ha ((outsideLift_mem a).mp h)
    have hb' : b.val∉S := fun h => hb ((outsideLift_mem b).mp h)
    have H := projected_path G hd S (avoiding_walk G (hc S hX' a.val b.val ha' hb'))
      (avoid_outsideLift hd X hx)
    simpa only [collapse_survivor] using H

theorem vertex_card [Fintype V] (v : V) :
    Fintype.card (Vertex v)=Fintype.card V-1 := by
  classical
  change Fintype.card {x : V // ¬ x=v}=Fintype.card V-1
  rw [Fintype.card_subtype_compl (fun x : V => x=v),Fintype.card_subtype_eq]

theorem exists_smaller_three [Fintype V] (hG : G.Loopless) (hc : DeletionThree G)
    (hs : 5 ≤ Fintype.card V) :
    ∃ (e : E) (hd : (G.ends e).1≠(G.ends e).2),
      4 ≤ Fintype.card (Vertex (G.ends e).2) ∧
      Fintype.card (Vertex (G.ends e).2)<Fintype.card V ∧
      (graph G hd).IsSimple ∧ DeletionThree (graph G hd) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have he : Nonempty E := by
    obtain ⟨a,b,hn⟩ := exists_pair_ne V
    rcases hc ∅ (by simp) a b (by simp) (by simp) with h|⟨P,_⟩
    · exact (hn h.1).elim
    · exact ⟨P.edge ⟨0,P.positive⟩⟩
  obtain ⟨e,he⟩ := exists_contraction_ready G hc he
  refine ⟨e,hG e,?_,?_,isSimple G (hG e),deletion_three_after_contract G e (hG e) hc he⟩ <;>
    rw [vertex_card] <;> omega

end

#print axioms deletion_three_after_contract
#print axioms exists_smaller_three

end Kuratowski.SimpleContraction

