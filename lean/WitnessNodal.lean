import Kuratowski.MarkedLinks
import Kuratowski.TwoPartWitness

/-! Any two different old edges allow simultaneous exterior replacement. -/
namespace Kuratowski.OnePart
open Classical TwoPartWitness
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {k : Kind}

theorem Outside.fresh {X : Subdivision k.graph G} {s t : V} {A : G.Path s t}
    (ho : Outside X A) (z : V) (hz : A.Interior z) : ¬OldVertex X z := by
  rintro ⟨j,i,hi⟩
  exact ho.2 z hz j i hi

theorem nodal_pair (X:Subdivision k.graph G) (i j:k.Edge) (hne:i≠j)
    (A:G.Path (X.branch (k.graph.ends i).1) (X.branch (k.graph.ends i).2))
    (B:G.Path (X.branch (k.graph.ends j).1) (X.branch (k.graph.ends j).2))
    (ho:Outside X A) (ho':Outside X B) (hd:Disjoint A.edges B.edges)
    (hi:∀ z,A.Interior z→¬B.Interior z) :
    ∃ S, IsKuratowski G S ∧ S \ X.edges = A.edges ∪ B.edges := by
  have lt (i : k.Edge) : (0 : Fin ((X.wire i).length+1)) < Fin.last (X.wire i).length :=
    (X.wire i).positive
  have h := distinct_carriers_local X hne (lt i) (lt j)
  rw [(X.wire i).first,(X.wire i).last,(X.wire j).first,(X.wire j).last] at h
  obtain ⟨Y,_,hy⟩ := h A B ho.1 ho'.1 hd ho.fresh ho'.fresh hi
  exact ⟨Y.edges,⟨k,Y,rfl⟩,hy⟩

end
end Kuratowski.OnePart
