import Kuratowski.BGComponents

namespace Kuratowski.UnitRouting

universe u v
variable {V : Type u} {E : Type v}

namespace Walk
variable {N : Network V E} {s t : V}

@[simp] theorem reindex_initial {s' t' : V} (hs : s=s') (ht : t=t') (w : Walk N s t) :
    (w.reindex hs ht).initial = w.initial := by cases hs; cases ht; rfl

theorem append_mem_left {z : V} (p : Walk N s t) (q : Walk N t z) {x : V}
    (h : x∈p.vertices) : x∈(p.append q).vertices := by
  rw [p.vertices_eq_initial,List.mem_append] at h
  rw [append_vertices,List.mem_append]
  rcases h with h | h
  · exact Or.inl h
  · have hh : x=t := List.mem_singleton.mp h
    exact Or.inr (hh ▸ q.start_mem)

theorem append_mem_right {z : V} (p : Walk N s t) (q : Walk N t z) {x : V}
    (h : x∈q.vertices) : x∈(p.append q).vertices := by
  rw [append_vertices,List.mem_append]
  exact Or.inr h

theorem halves_simple {z : V} (p : Walk N s t) (q : Walk N t z)
    (h : (p.append q).vertices.Nodup) :
    p.vertices.Nodup ∧ q.vertices.Nodup ∧ ∀ x∈p.vertices, x∈q.vertices → x=t := by
  rw [append_vertices,List.nodup_append] at h
  obtain ⟨hl,hr,hcross⟩ := h
  refine ⟨?_,hr,fun x hx hq => ?_⟩
  · rw [p.vertices_eq_initial,List.nodup_append]
    refine ⟨hl,by simp,fun x hx y hy => ?_⟩
    have hh : y=t := List.mem_singleton.mp hy
    exact hcross x hx y (hh ▸ q.start_mem)
  · rw [p.vertices_eq_initial,List.mem_append] at hx
    rcases hx with hx | hx
    · exact False.elim (hcross x hx x hq rfl)
    · exact List.mem_singleton.mp hx

end Walk

namespace Stage
open Split
variable [DecidableEq V]
variable (G : Graph V E)

@[simp] theorem edgeWalk_initial {e : E} {a b : V} (h : G.Joins e a b) :
    (edgeWalk G h).initial = [a] := by
  rw [edgeWalk,Walk.reindex_initial]
  change [(oriented G).tail (direction G e a)] = _
  rw [(direction_endpoints h).1]

def reverseWalk : {a b : V} → UWalk G a b → UWalk G b a
  | _, _, .nil a => .nil a
  | _, _, .cons e w =>
      (reverseWalk w).append (edgeWalk G (arc_joins e).symm)

theorem reverseWalk_subset {a b : V} (w : UWalk G a b) (x : V)
    (h : x∈(reverseWalk G w).vertices) : x∈w.vertices := by
  induction w with
  | nil a => exact h
  | cons e w ih =>
    rcases (reverseWalk G w).append_mem (edgeWalk G (arc_joins e).symm) h with hr | hr
    · exact List.mem_cons_of_mem _ (ih hr)
    · rw [edgeWalk_vertices] at hr
      rcases List.mem_cons.mp hr with hr | hr
      · exact List.mem_cons_of_mem _ (hr ▸ w.start_mem)
      · have hh : x=(oriented G).tail e := List.mem_singleton.mp hr
        exact List.mem_cons.mpr (Or.inl hh)

omit [DecidableEq V] in
theorem reach_vertices_in_component [Fintype V] {S : Finset V} {x y : V}
    (w : UWalk G x y) (hw : ∀ a∈w.vertices, a∉S) :
    ∀ a∈w.vertices, a∈Component G S x := by
  intro a ha
  obtain ⟨p,hp,_⟩ := w.prefix_at a ha
  exact (mem_component _ _ _ _).mpr ⟨p,fun b hb => hw b (hp.subset hb)⟩

theorem component_paths [Fintype V] {S : Finset V} {x a b : V}
    (ha : a∈Component G S x) (hb : b∈Component G S x) :
    ∃ p : UWalk G a b, p.vertices.Nodup ∧ ∀ a∈p.vertices, a∈Component G S x := by
  obtain ⟨wa,havoida⟩ := (mem_component _ _ _ _).mp ha
  obtain ⟨wb,havoidb⟩ := (mem_component _ _ _ _).mp hb
  obtain ⟨p,hsub,hp⟩ := ((reverseWalk G wa).append wb).simple_subwalk
  refine ⟨p,hp,fun v hv => ?_⟩
  rcases (reverseWalk G wa).append_mem wb (hsub.subset hv) with ha | hb
  · exact reach_vertices_in_component G wa havoida v (reverseWalk_subset G wa v ha)
  · exact reach_vertices_in_component G wb havoidb v hb

theorem exists_three_contacts_with {R U : Finset V} {a : V}
    (ha : a∈R) (hu : a∈U) (hR : 3≤R.card) :
    ∃ b∈R, ∃ c∈R, a≠b ∧ a≠c ∧ b≠c ∧ a∈U := by
  have hb₀ : 0 < (R.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hb₀
  have hc₀ : 0 < ((R.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hc₀
  obtain ⟨hba,hbR⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcb,hcaR⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca,hcR⟩ := Finset.mem_erase.mp hcaR
  exact ⟨b,hbR,c,hcR,Ne.symm hba,Ne.symm hca,Ne.symm hcb,hu⟩

def Use {a b : V} (p : G.Path a b) (v : V) : Prop := ∃ i, p.vertex i=v
structure AttachedTripod (K : Finset V) (a b c : V) where
  center : V
  center_mem : center∈K
  left : G.Path a center
  right : G.Path center b
  third : G.Path c center
  left_inside : ∀ v, Use G left v → v∈K ∨ v=a
  right_inside : ∀ v, Use G right v → v∈K ∨ v=b
  third_inside : ∀ v, Use G third v → v∈K ∨ v=c
  left_right : ∀ v, Use G left v → Use G right v → v=center
  left_third : ∀ v, Use G left v → Use G third v → v=center
  right_third : ∀ v, Use G right v → Use G third v → v=center


theorem component_tripod [Fintype V] {S : Finset V} {x a b c : V}
    (ha : a∈Contacts G S (Component G S x))
    (hb : b∈Contacts G S (Component G S x))
    (hc : c∈Contacts G S (Component G S x))
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Nonempty (AttachedTripod G (Component G S x) a b c) := by
  let K := Component G S x
  change a∈Contacts G S K at ha
  change b∈Contacts G S K at hb
  change c∈Contacts G S K at hc
  obtain ⟨haS,ra,hra,ea,hea⟩ := (mem_contacts _ _ _ _).mp ha
  obtain ⟨hbS,rb,hrb,eb,heb⟩ := (mem_contacts _ _ _ _).mp hb
  obtain ⟨hcS,rc,hrc,ec,hec⟩ := (mem_contacts _ _ _ _).mp hc
  have haK : a∉K := fun h => component_outside G h haS
  have hbK : b∉K := fun h => component_outside G h hbS
  have hcK : c∉K := fun h => component_outside G h hcS
  obtain ⟨m,hm,hmK⟩ := component_paths G hra hrb
  let X := edgeWalk G hea.symm
  let Y := edgeWalk G heb
  let p := X.append (m.append Y)
  have hshape : p.vertices = [a] ++ (m.vertices ++ [b]) := by
    change (X.append (m.append Y)).vertices = _
    rw [Walk.append_vertices,Walk.append_vertices]
    change (edgeWalk G hea.symm).initial ++
      (m.initial ++ (edgeWalk G heb).vertices) = _
    rw [edgeWalk_initial,edgeWalk_vertices,m.vertices_eq_initial]
    simp [List.append_assoc]
  have hps : p.vertices.Nodup := by
    rw [hshape,List.nodup_append]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hm,by simp,fun v hv w hw => ?_⟩
      have hh : w=b := List.mem_singleton.mp hw
      subst w
      exact fun he => hbK (he ▸ hmK _ hv)
    · intro v hv w hw
      have hh : v=a := List.mem_singleton.mp hv
      subst v
      rcases List.mem_append.mp hw with hh | hh
      · exact fun he => haK (he.symm ▸ hmK _ hh)
      · have hh' : w=b := List.mem_singleton.mp hh
        simpa [hh'] using hab
  have p_class (v : V) (hv : v∈p.vertices) : v∈K ∨ v=a ∨ v=b := by
    rw [hshape,List.mem_append,List.mem_append] at hv
    rcases hv with h | h | h
    · exact Or.inr (Or.inl (List.mem_singleton.mp h))
    · exact Or.inl (hmK _ h)
    · exact Or.inr (Or.inr (List.mem_singleton.mp h))
  have hraP : ra∈p.vertices :=
    X.append_mem_right _ (m.append_mem_left Y m.start_mem)
  have hcP : c∉p.vertices := by
    intro hm
    rcases p_class c hm with h | h | h
    · exact hcK h
    · exact hac h.symm
    · exact hbc h.symm
  obtain ⟨m₃,_,hm₃⟩ := component_paths G hrc hra
  let Z := edgeWalk G hec.symm
  obtain ⟨w,hwsub,hwN⟩ := (Z.append m₃).simple_subwalk
  have w_class (v : V) (hv : v∈w.vertices) : v∈K ∨ v=c := by
    rcases Z.append_mem m₃ (hwsub.subset hv) with hh | hh
    · change v∈(edgeWalk G hec.symm).vertices at hh
      rw [edgeWalk_vertices] at hh
      rcases List.mem_cons.mp hh with h | h
      · exact Or.inr h
      · exact Or.inl ((List.mem_singleton.mp h).symm ▸ hrc)
    · exact Or.inl (hm₃ _ hh)
  obtain ⟨r,z,hrP,hzw,havoid⟩ := w.first_hit (fun v => v∈p.vertices)
    ⟨ra,w.end_mem,hraP⟩
  have hzN := hzw.nodup hwN
  have hrK : r∈K := by
    rcases w_class r (hzw.subset z.end_mem) with h | h
    · exact h
    · exact False.elim (hcP (h ▸ hrP))
  obtain ⟨p₁,p₂,hp⟩ := p.split_at r hrP
  have hppN : (p₁.append p₂).vertices.Nodup := by rwa [hp]
  obtain ⟨hn₁,hn₂,h12⟩ := p₁.halves_simple p₂ hppN
  have h₁ (v : V) (h : v∈p₁.vertices) : v∈p.vertices := hp ▸ p₁.append_mem_left p₂ h
  have h₂ (v : V) (h : v∈p₂.vertices) : v∈p.vertices := hp ▸ p₁.append_mem_right p₂ h
  have meet_third (v : V) (h : v∈p.vertices) (hz : v∈z.vertices) : v=r := by
    rw [z.vertices_eq_initial,List.mem_append] at hz
    rcases hz with hh | hh
    · exact False.elim (havoid v hh h)
    · exact List.mem_singleton.mp hh
  have haR : a≠r := fun h => haK (h.symm ▸ hrK)
  have hbR : r≠b := fun h => hbK (h ▸ hrK)
  have hcR : c≠r := fun h => hcK (h.symm ▸ hrK)
  let pl := toGraphPath p₁ hn₁ haR
  let pr := toGraphPath p₂ hn₂ hbR
  let pt := toGraphPath z hzN hcR
  have hl (v) : Use G pl v ↔ v∈p₁.vertices := toGraphPath_vertex_mem p₁ hn₁ haR v
  have hr (v) : Use G pr v ↔ v∈p₂.vertices := toGraphPath_vertex_mem p₂ hn₂ hbR v
  have ht (v) : Use G pt v ↔ v∈z.vertices := toGraphPath_vertex_mem z hzN hcR v
  refine ⟨⟨r,hrK,pl,pr,pt,?_,?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    have hh := (hl v).mp hv
    rcases p_class v (h₁ v hh) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst v
      exact False.elim (hbR (h12 b hh p₂.end_mem).symm)
  · intro v hv
    have hh := (hr v).mp hv
    rcases p_class v (h₂ v hh) with h | h | h
    · exact Or.inl h
    · subst v
      exact False.elim (haR (h12 a p₁.start_mem hh))
    · exact Or.inr h
  · exact fun v hv => w_class v (hzw.subset ((ht v).mp hv))
  · exact fun v hl' hr' => h12 v ((hl v).mp hl') ((hr v).mp hr')
  · exact fun v hl' ht' => meet_third v (h₁ v ((hl v).mp hl')) ((ht v).mp ht')
  · exact fun v hr' ht' => meet_third v (h₂ v ((hr v).mp hr')) ((ht v).mp ht')

def InteriorConnected (U : Finset V) : Prop :=
  ∀ a∈U, ∀ b∈U, ∃ w : UWalk G a b, ∀ v∈w.vertices, v∈U

theorem interior_tripod_exists [Fintype V] {S U : Finset V} {x y : V}
    (hS : 3≤S.card) (hx : x∉S) (hy : y∈S)
    (hxU : x∈U) (hyU : y∈U) (hU : InteriorConnected G U)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    ∃ a∈S, ∃ b∈S, ∃ c∈S, a∈U ∧
      Nonempty (AttachedTripod G (Component G S x) a b c) := by
  obtain ⟨w,hw⟩ := hU x hxU y hyU
  obtain ⟨a,ha,haU⟩ := interior_contact G w hx hy hw
  obtain ⟨b,hb,c,hc',hab,hac,hbc,_⟩ :=
    exists_three_contacts_with ha haU (outside_component_three_contacts G hS hx hc)
  exact ⟨a,((mem_contacts _ _ _ _).mp ha).1,
         b,((mem_contacts _ _ _ _).mp hb).1,
         c,((mem_contacts _ _ _ _).mp hc').1,
         haU,component_tripod G ha hb hc' hab hac hbc⟩

theorem omitted_edge_or_attached_tripod [Fintype V] {S U : Finset V} (F : Finset E)
    (hS : 3≤S.card) (hproper : (∃ x : V, x∉S) ∨ ∃ e : E, e∉F)
    (hout : ∀ x∉S, x∈U) (hold : ∃ y∈S, y∈U) (hU : InteriorConnected G U)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    (∃ e∉F, (G.ends e).1∈S ∧ (G.ends e).2∈S) ∨
      ∃ x∉S, ∃ a∈S, ∃ b∈S, ∃ c∈S, a∈U ∧
        Nonempty (AttachedTripod G (Component G S x) a b c) := by
  classical
  by_cases he : ∃ e∉F, (G.ends e).1∈S ∧ (G.ends e).2∈S
  · exact Or.inl he
  · right
    have hX : ∃ x : V, x∉S := by
      rcases hproper with h | ⟨e,heF⟩
      · exact h
      · by_contra hv
        exact he ⟨e,heF,by by_contra h; exact hv ⟨_,h⟩,by by_contra h; exact hv ⟨_,h⟩⟩
    obtain ⟨x,hx⟩ := hX
    obtain ⟨y,hy,hyU⟩ := hold
    exact ⟨x,hx,interior_tripod_exists G hS hx hy (hout _ hx) hyU hU hc⟩

#print axioms component_paths
#print axioms component_tripod
#print axioms interior_tripod_exists
#print axioms omitted_edge_or_attached_tripod

end Stage
end Kuratowski.UnitRouting
