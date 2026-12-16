import GraftRelabel
import RootedNotchGeometry

namespace Kuratowski.Rotation.Graft
open Classical RootedNotch LabelContraction SpanningExtraction
noncomputable section

variable {V E S : Type} {G : Graph V E} (T : TreeData G) (atStub : S → V) (root : V)
variable [Fintype V] [Fintype S]

def Stem.fromRooted (B : RootedBook T atStub root) : Stem (Token T (S:=S)) where
  vs := initial T atStub root
  ps := bands T (S:=S)
  root := rootPort T
  tail := B.tail
  fresh := book_nodup T atStub root
  ends := bands_admissible T atStub root
  ribbons := bands_nodup T
  free := RootedBook.liveToken_not_band T (.inr ())
  contour := B.arc_perm
  inventory := B.flat_perm
  span := B.span

theorem rooted_connected : Connected (initial T atStub root) (bands T (S:=S)) := by
  let W := initial T atStub root
  let ps := bands T (S:=S)
  have link {a b : Token T (S:=S)} (h : owner T atStub root a = owner T atStub root b) :
      ForestReach W ps a b := by
    refine .vertex ⟨word T atStub root (owner T atStub root a),?_,?_,?_⟩
    · exact List.mem_map.mpr ⟨_,by simp,rfl⟩
    · exact (mem_word T atStub root _ _).mpr rfl
    · exact (mem_word T atStub root _ _).mpr h.symm
  have move (e : T.edges) (x y : V) (h : G.Joins e.val x y) :
      ForestReach W ps (marker T x) (marker T y) := by
    have edge : ForestReach W ps (dart T e false) (dart T e true) :=
      .edge (band_mem T e)
    change G.ends e.val = (x,y) ∨ G.ends e.val = (y,x) at h
    rcases h with h|h
    · have hL : owner T atStub root (marker T x) = owner T atStub root (dart T e false : Token T (S:=S)) :=
        (congrArg Prod.fst h).symm
      have hR : owner T atStub root (dart T e true : Token T (S:=S)) = owner T atStub root (marker T y) :=
        congrArg Prod.snd h
      exact (link hL).trans (edge.trans (link hR))
    · have hL : owner T atStub root (marker T x) = owner T atStub root (dart T e true : Token T (S:=S)) :=
        (congrArg Prod.snd h).symm
      have hR : owner T atStub root (dart T e false : Token T (S:=S)) = owner T atStub root (marker T y) :=
        congrArg Prod.fst h
      exact (link hL).trans (edge.symm.trans (link hR))
  intro a _ b _
  let x := owner T atStub root a
  let y := owner T atStub root b
  have H : ForestReach W ps (marker T x) (marker T y) := by
    by_cases h : x=y
    · rw [h]
      exact .refl _
    · let P := T.route h
      have H' (i : Fin (P.length+1)) :
          ForestReach W ps (marker T x) (marker T (P.vertex i)) := by
        induction i using Fin.induction with
        | zero =>
          rw [P.first]
          exact .refl _
        | succ i ih =>
          have he := T.route_edges h ((P.mem_edges _).mpr ⟨i,rfl⟩)
          exact ih.trans (move ⟨P.edge i,he⟩ _ _ (P.adjacent i))
      have K := H' (Fin.last P.length)
      rwa [P.last] at K
  have ha : ForestReach W ps a (marker T x) := link rfl
  have hb : ForestReach W ps (marker T y) b := link rfl
  exact ha.trans (H.trans hb)

end
end Kuratowski.Rotation.Graft
