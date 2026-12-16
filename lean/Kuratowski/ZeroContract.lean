import Kuratowski.ZeroTransport
import Kuratowski.ContractionLift
import Kuratowski.ContractionConnectivity

/-! The pole-deleted minor is edge-faithful off both sides of the
contracted edge. Its covering rim lifts to a native simple rim. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity
open scoped Classical
noncomputable section

variable {V E : Type} {u v : V} (G : Graph V E) (h : u≠v)

def poles : Bool ↪ V where
  toFun := fun b => if b then v else u
  inj' := by
    intro b c he
    cases b <;> cases c <;> simp [h,Ne.symm h] at he ⊢

abbrev residual := PoleDeletion.OutsideVertex (SimpleContraction.pole h)
def verts : residual h ↪ V :=
  (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)

theorem verts_away (x : residual h) : Away (poles h) (verts h x) := by
  intro b
  cases b
  · exact fun he => x.2 (Subtype.ext he)
  · exact x.1.2

def residualOf {x : V} (hx : Away (poles h) x) : residual h :=
  ⟨⟨x,hx true⟩,fun he => hx false (congrArg Subtype.val he)⟩

variable [LinearOrder V]

abbrev remEdge := PoleDeletion.OutsideEdge (SimpleContraction.graph G h) (SimpleContraction.pole h)
abbrev remGraph := PoleDeletion.graph (G:=SimpleContraction.graph G h) (SimpleContraction.pole h)
def edges : remEdge G h ↪ E :=
  (Function.Embedding.subtype _).trans (SimpleContraction.repEmbedding G h)

theorem verts_joins {x y : residual h} {e : remEdge G h} (he : (remGraph G h).Joins e x y) :
    G.Joins (edges G h e) (verts h x) (verts h y) := by
  have hh : (SimpleContraction.graph G h).Joins e.val x.val y.val := by
    rcases he with he|he
    · exact Or.inl (congrArg (Prod.map Subtype.val Subtype.val) he)
    · exact Or.inr (congrArg (Prod.map Subtype.val Subtype.val) he)
  have hl := SimpleContraction.lift_joins G h hh
  rw [SimpleContraction.lift,ite_eq_right x.2,SimpleContraction.lift,ite_eq_right y.2] at hl
  exact hl

theorem rem_adj {x y : residual h} (hG : G.Loopless) (ha : Adj G (verts h x) (verts h y)) :
    Adj (remGraph G h) x y := by
  have hn : x.val≠y.val := fun e => ha.ne hG (congrArg Subtype.val e)
  obtain ⟨f,hf⟩ := ha
  obtain ⟨j,hj⟩ := SimpleContraction.has_ordinary_join G h hf hn
  have hn' : ¬(SimpleContraction.graph G h).Incident j (SimpleContraction.pole h) := by
    unfold Graph.Incident
    rcases hj with hj|hj <;> rw [hj] <;> simp [x.2,y.2]
  let e : remEdge G h := ⟨j,hn'⟩
  refine ⟨e,?_⟩
  rcases hj with hj|hj
  · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hj)) (Subtype.ext (congrArg Prod.snd hj)))
  · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst hj)) (Subtype.ext (congrArg Prod.snd hj)))

theorem rem_iff (hG : G.Loopless) (d : V×V) :
    (∃ x : residual h × residual h, Adj (remGraph G h) x.1 x.2 ∧ Prod.map (verts h) (verts h) x=d)
      ↔ Old G (poles h) d := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨e,he⟩,rfl⟩
    exact ⟨verts_away _ _,verts_away _ _,⟨_,verts_joins _ _ he⟩⟩
  · rintro ⟨hx,hy,ha⟩
    let x := residualOf h hx
    let y := residualOf h hy
    exact ⟨(x,y),rem_adj G h hG ha,rfl⟩

def expandRim {n : ℕ} [NeZero n] (R : SimpleRim.Rim (remGraph G h) n) :
    SimpleRim.Rim G n where
  vertex := R.vertex.trans (verts h)
  edge := R.edge.trans (edges G h)
  next i := verts_joins G h (R.next i)

theorem expandRim_ports {n : ℕ} [NeZero n] (R : SimpleRim.Rim (remGraph G h) n) :
    (expandRim G h R).ports = R.ports.map (verts h) := by
  rw [SimpleRim.Rim.ports,SimpleRim.Rim.ports,List.map_ofFn]
  rfl

variable [Fintype V]
theorem contact_neighbor [Fintype (SimpleContraction.Edge G h)] {x : V} (hx : Away (poles h) x) (ha : Contact G (poles h) x) :
    (residualOf h hx).val ∈ PoleDeletion.neighbors (SimpleContraction.graph G h)
      (SimpleContraction.pole h) := by
  obtain ⟨b,e,he⟩ := ha
  have h1 : SimpleContraction.collapse h (poles h b) = SimpleContraction.pole h := by
    cases b
    · exact SimpleContraction.collapse_left _
    · exact SimpleContraction.collapse_right _
  have h2 : SimpleContraction.collapse h x=(residualOf h hx).val :=
    SimpleContraction.collapse_survivor h (residualOf h hx).val
  have hne : SimpleContraction.collapse h (poles h b) ≠ SimpleContraction.collapse h x := by
    rw [h1,h2]
    exact Ne.symm (residualOf h hx).2
  have hj := SimpleContraction.has_join G h he hne
  rw [h1,h2] at hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩

theorem residual_count [Fintype (residual h)] (hn : 2≤Fintype.card V) :
    Fintype.card (residual h) + 2 = Fintype.card V := by
  have hr : Fintype.card (residual h) = Fintype.card (SimpleContraction.Vertex v) - 1 := by
    rw [show Fintype.card (residual h) = _ from Fintype.card_subtype_compl
      (fun a => a=SimpleContraction.pole h),Fintype.card_subtype_eq]
  rw [hr,SimpleContraction.vertex_card]
  omega

#print axioms rem_iff
#print axioms contact_neighbor
end
end Kuratowski.Zero
