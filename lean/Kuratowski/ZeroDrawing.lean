import Kuratowski.ZeroInduction
import CoreBridges
import NativePathReach

/-! A crossing-free certified PL drawing of every simple graph that
stays connected after two deletions and contains no obstruction. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity SpanningExtraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

omit [Fintype V] in
theorem three_of_two (hG : G.Loopless) (hc : CoreBridges.ConnectedAfterTwo G Finset.univ) :
    UnitRouting.Stage.DeletionThree G := by
  intro X hx a b ha hb
  have hh : Relation.EqvGen (G.StepGood (fun x => x∉X)) a b := by
    have hrel : CoreBridges.DeletedAdj G Finset.univ X = G.StepGood (fun x => x∉X) := by
      funext a b
      simp [CoreBridges.DeletedAdj,Graph.StepGood]
    rw [← hrel]
    exact hc X (by omega) a b ha hb
  rcases Graph.path_of_eqvgen hG hh with he|hP
  · exact Or.inl ⟨he,ha⟩
  · exact Or.inr hP

omit [Fintype V] in
theorem all_reach (hc : UnitRouting.Stage.DeletionThree G) (es : List (allEdges (E:=E)))
    (ha : ∀ e,e∈es) (v w : V) : VertexReach G es v w := by
  rcases hc ∅ (by simp) v w (by simp) (by simp) with ⟨rfl,_⟩|⟨P,_⟩
  · exact .refl _
  · exact P.eqvgen_vertex _ (fun i => ⟨⟨P.edge i,Finset.mem_univ _⟩,ha _,P.adjacent i⟩)

theorem Sphere.book [DecidableEq E] [Nonempty V]
    (S : Sphere G) (hc : UnitRouting.Stage.DeletionThree G) :
    ∃ ts cs : List (allEdges (E:=E)), (∀ e,e∈ts++cs) ∧
      ∃ Q : EulerBook S.rot.initial (ribbons ts) (ribbons cs),Q.faces=S.F := by
  let es : List (allEdges (E:=E)) := Finset.univ.toList
  have hn : es.Nodup := Finset.nodup_toList _
  have ha (e : allEdges (E:=E)) : e∈es := by simp [es]
  obtain ⟨hh,hL⟩ := S.native es hn ha
  obtain ⟨ts,cs,_,hs,hQ⟩ := Native.native_euler_book S.rot es hn ha (all_reach hc es ha)
    S.F S.faces hh hL
  exact ⟨ts,cs,hs,hQ⟩

theorem Sphere.drawing [Nonempty V] (S : Sphere G) (hG : G.Loopless)
    (hc : UnitRouting.Stage.DeletionThree G) : ∃ D : PL.Drawing G Finset.univ,D.crossings=0 := by
  obtain ⟨ts,cs,hs,Q,_⟩ := S.book hc
  exact (S.rot.graphDarts ts cs hs).drawing_of_euler₂ hG Q.wordNodup Q.words_nonempty Q.ribbons_nodup
    Q.ends_admissible Q.cycle_free_tree Q.spanning_count Q.faces Q.faces_nodup Q.faces_nonempty
    Q.successor_rel Q.euler_two

omit [Fintype V] in
theorem tiny_drawing [Subsingleton V] (hG : G.Loopless) :
    ∃ D : PL.Drawing G Finset.univ,D.crossings=0 := by
  have he (e : (Finset.univ : Finset E)) : False := hG e.val (Subsingleton.elim _ _)
  let C : PL.CurveSystem G Finset.univ := {
    place := ⟨fun _ => (0,0),fun _ _ _ => Subsingleton.elim _ _⟩
    arc := fun e => (he e).elim
    begin_at := fun e => (he e).elim
    end_at := fun e => (he e).elim
    avoid_vertices := fun e => (he e).elim
  }
  exact ⟨⟨C,fun e => (he e).elim,fun e => (he e).elim,0,Fin.elim0,
    fun i => Fin.elim0 i,fun e => (he e).elim⟩,rfl⟩

theorem simple_three (G : Graph V E) (hG : G.IsSimple) (hc : UnitRouting.Stage.DeletionThree G)
    (hNo : ∀ S,¬IsKuratowski G S) : ∃ D : PL.Drawing G Finset.univ,D.crossings=0 := by
  by_cases hn : 2≤Fintype.card V
  · let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨S⟩ := spherical G hG hc hn hNo
    exact S.drawing hG.1 hc
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact tiny_drawing hG.1

theorem simple_two_connected (G : Graph V E) (hG : G.IsSimple)
    (hc : CoreBridges.ConnectedAfterTwo G Finset.univ) (hNo : ∀ S,¬IsKuratowski G S) :
    ∃ D : PL.Drawing G Finset.univ,D.crossings=0 :=
  simple_three G hG (three_of_two hG.1 hc) hNo

#print axioms simple_three
#print axioms simple_two_connected
end
end Kuratowski.Zero
