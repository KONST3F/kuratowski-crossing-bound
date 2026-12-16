import Kuratowski.Graph
import Mathlib.Data.Finset.Card

namespace Kuratowski
open scoped BigOperators
universe u v u' v'
section
variable {V : Type u} {E : Type v}

instance [DecidableEq V] (G : Graph V E) (e : E) (x : V) :
    Decidable (G.Incident e x) :=
  inferInstanceAs (Decidable ((G.ends e).1=x ∨ (G.ends e).2=x))

theorem Graph.degreeOn_eq [DecidableEq V] (G : Graph V E) (F : Finset E) (x : V) :
    G.degreeOn F x = (F.filter fun e => G.Incident e x).card := by
  apply congrArg Finset.card
  ext e
  simp

theorem Graph.degreeOn_mono (G : Graph V E) {F B : Finset E} {x : V} (h : F ⊆ B) :
    G.degreeOn F x ≤ G.degreeOn B x := by
  classical
  rw [G.degreeOn_eq,G.degreeOn_eq]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

namespace Graph.Path
variable {G : Graph V E} {s t : V}

theorem first_edge_injective (P : G.Path s t) {i : Fin P.length} (h : G.Incident (P.edge i) s) :
    i.val=0 := by
  rcases P.incident_at h with hh|hh
  · have he := P.vertex.injective (hh.trans P.first.symm)
    exact congrArg Fin.val he
  · have he := P.vertex.injective (hh.trans P.first.symm)
    have hv := congrArg Fin.val he
    change i.val+1=0 at hv
    omega

theorem last_edge_injective (P : G.Path s t) {i : Fin P.length} (h : G.Incident (P.edge i) t) :
    i.val+1=P.length := by
  rcases P.incident_at h with hh|hh
  · have he := P.vertex.injective (hh.trans P.last.symm)
    have hv := congrArg Fin.val he
    change i.val=P.length at hv
    have hi := i.isLt
    omega
  · have he := P.vertex.injective (hh.trans P.last.symm)
    exact congrArg Fin.val he

theorem initial_incident_unique (P : G.Path s t) {e f : E}
    (he : e∈P.edges) (hf : f∈P.edges)
    (his : G.Incident e s) (hfs : G.Incident f s) : e=f := by
  obtain ⟨i,rfl⟩ := (P.mem_edges e).mp he
  obtain ⟨j,rfl⟩ := (P.mem_edges f).mp hf
  exact congrArg P.edge (Fin.ext ((P.first_edge_injective his).trans (P.first_edge_injective hfs).symm))

theorem terminal_incident_unique (P : G.Path s t) {e f : E}
    (he : e∈P.edges) (hf : f∈P.edges)
    (his : G.Incident e t) (hfs : G.Incident f t) : e=f := by
  obtain ⟨i,rfl⟩ := (P.mem_edges e).mp he
  obtain ⟨j,rfl⟩ := (P.mem_edges f).mp hf
  have hi := P.last_edge_injective his
  have hj := P.last_edge_injective hfs
  exact congrArg P.edge (Fin.ext (by omega))

theorem degree_le_two (P : G.Path s t) (x : V) :
    G.degreeOn P.edges x ≤ 2 := by
  classical
  rw [G.degreeOn_eq]
  let I := Finset.univ.filter (fun i : Fin P.length => G.Incident (P.edge i) x)
  have he : P.edges.filter (fun e => G.Incident e x) = I.map P.edge := by
    ext e
    simp [I]
    constructor
    · rintro ⟨⟨i,hi⟩,hx⟩
      exact ⟨i,hi ▸ hx,hi⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
  rw [he,Finset.card_map]
  by_cases hI : I.Nonempty
  · obtain ⟨j,hj⟩ := hI
    have hjx : G.Incident (P.edge j) x := (Finset.mem_filter.mp hj).2
    obtain ⟨r,hr⟩ := P.incident_vertex (e:=P.edge j) ((P.mem_edges _).mpr ⟨j,rfl⟩) hjx
    calc
      I.card ≤ ({r.val,r.val-1} : Finset ℕ).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin P.length => i.val) ?_
          (by intro i hi j hj h; exact Fin.ext h)
        intro i hi
        have hix : G.Incident (P.edge i) x := (Finset.mem_filter.mp hi).2
        change i.val∈({r.val,r.val-1} : Finset ℕ)
        rw [Finset.mem_insert,Finset.mem_singleton]
        rcases P.incident_at hix with hh|hh
        · exact Or.inl (congrArg Fin.val (P.vertex.injective (hh.trans hr.symm)))
        · have hv := congrArg Fin.val (P.vertex.injective (hh.trans hr.symm))
          change i.val+1=r.val at hv
          exact Or.inr (by omega)
      _ ≤ 2 := Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

end Graph.Path

namespace Subdivision
variable {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
variable {H : Graph U L} {G : Graph V E} [Fintype L]

theorem branch_degree (S : Subdivision H G) (x : U) :
    H.degreeOn Finset.univ x ≤ G.degreeOn S.edges (S.branch x) := by
  classical
  let I : Finset L := Finset.univ.filter fun e => H.Incident e x
  let B : Finset E := S.edges.filter fun e => G.Incident e (S.branch x)
  have hx (j : I) : ∃ e∈(S.wire j.val).edges, G.Incident e (S.branch x) := by
    have hj : H.Incident j.val x := (Finset.mem_filter.mp j.property).2
    rcases hj with hj|hj
    · simpa only [hj] using (S.wire j.val).initial_incident
    · simpa only [hj] using (S.wire j.val).terminal_incident
  let f (j : I) : E := (hx j).choose
  have hB (j : I) : f j ∈ B := by
    apply Finset.mem_filter.mpr
    exact ⟨(S.mem_edges (f j)).mpr ⟨j.val,(hx j).choose_spec.1⟩,(hx j).choose_spec.2⟩
  have hI : I.attach.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f (fun j _ => hB j)
    intro i _ j _ hij
    apply Subtype.ext
    by_contra hn
    have hd := Finset.disjoint_left.mp (S.edge_disjoint i.val j.val hn)
    have hj : f j∈(S.wire j.val).edges := (hx j).choose_spec.1
    rw [← hij] at hj
    exact hd (hx i).choose_spec.1 hj
  rw [Finset.card_attach] at hI
  simpa only [I,B,Graph.degreeOn_eq] using hI

end Subdivision

namespace Kind

private instance decVertices (k : Kind) : DecidableEq k.Vertex := by
  cases k <;> unfold Vertex <;> infer_instance

private theorem k5_deg : ∀ x : Kind.K5.Vertex, 3 ≤
    (Finset.univ.filter fun e : Kind.K5.Edge => Kind.K5.graph.Incident e x).card := by decide

private theorem k33_deg : ∀ x : Kind.K33.Vertex, 3 ≤
    (Finset.univ.filter fun e : Kind.K33.Edge => Kind.K33.graph.Incident e x).card := by decide

theorem degree_ge_three (k : Kind) (x : k.Vertex) :
    3 ≤ k.graph.degreeOn Finset.univ x := by
  rw [Graph.degreeOn_eq]
  cases k
  · exact k5_deg x
  · exact k33_deg x

end Kind

theorem Subdivision.kuratowski_branch_degree {k : Kind} {G : Graph V E}
    (D : Subdivision k.graph G) (x : k.Vertex) : 3 ≤ G.degreeOn D.edges (D.branch x) :=
  (k.degree_ge_three x).trans (D.branch_degree x)

end
end Kuratowski

