import Kuratowski.NativeExits

namespace Kuratowski.UnitRouting

universe u v
variable {V : Type u} {E : Type v}

namespace Walk
variable {N : Network V E} {s t : V}

def initial : {s t : V} → Walk N s t → List V
  | _, _, .nil _ => []
  | _, _, .cons e w => N.tail e :: initial w

theorem vertices_eq_initial (w : Walk N s t) : w.vertices = w.initial ++ [t] := by
  induction w with
  | nil _ => rfl
  | cons e w ih =>
    change N.tail e :: w.vertices = N.tail e :: (w.initial ++ [_])
    exact congrArg (List.cons (N.tail e)) ih

theorem start_mem (w : Walk N s t) : s ∈ w.vertices :=
  (w.mem_vertices_iff s).mpr ⟨0,w.vertexAt_first⟩

theorem end_mem (w : Walk N s t) : t ∈ w.vertices := by simp [w.vertices_eq_initial]

theorem append_vertices {z : V} (p : Walk N s t) (q : Walk N t z) :
    (p.append q).vertices = p.initial ++ q.vertices := by
  induction p with
  | nil _ => rfl
  | cons e p ih =>
    change N.tail e :: (p.append q).vertices = N.tail e :: (p.initial ++ q.vertices)
    exact congrArg (List.cons (N.tail e)) (ih q)

theorem append_mem {z : V} (p : Walk N s t) (q : Walk N t z) {x : V}
    (h : x ∈ (p.append q).vertices) : x ∈ p.vertices ∨ x∈q.vertices := by
  rw [append_vertices,List.mem_append] at h
  exact h.imp_left fun hh => by
    rw [vertices_eq_initial,List.mem_append]
    exact Or.inl hh

theorem initial_mem (p : Walk N s t) {x : V} (h : x∈p.initial) : x∈p.vertices := by
  rw [vertices_eq_initial,List.mem_append]
  exact Or.inl h

theorem simple_subwalk (w : Walk N s t) :
    ∃ p : Walk N s t, p.vertices.Sublist w.vertices ∧ p.vertices.Nodup := by
  classical
  induction w with
  | nil x => exact ⟨.nil x,List.Sublist.refl _,by simp [vertices]⟩
  | cons e w ih =>
    obtain ⟨p,hsub,hp⟩ := ih
    by_cases h : N.tail e ∈ p.vertices
    · obtain ⟨r,hr,_⟩ := p.suffix_at (N.tail e) h
      exact ⟨r,List.Sublist.cons _ (hr.trans hsub),hr.nodup hp⟩
    · exact ⟨.cons e p,List.Sublist.cons_cons _ hsub,List.nodup_cons.mpr ⟨h,hp⟩⟩

theorem leaves_set [DecidableEq V] (w : Walk N s t) (S : Finset V)
    (hs : s∈S) (ht : t∉S) : ∃ e : E, N.tail e∈S ∧ N.head e∉S ∧ N.head e∈w.vertices := by
  classical
  induction w with
  | nil x => exact False.elim (ht hs)
  | cons e w ih =>
    by_cases h : N.head e ∈ S
    · obtain ⟨f,h₁,h₂,h₃⟩ := ih h ht
      exact ⟨f,h₁,h₂,List.mem_cons_of_mem _ h₃⟩
    · exact ⟨e,hs,h,List.mem_cons_of_mem _ w.start_mem⟩

theorem split_at (w : Walk N s t) (x : V) (h : x∈w.vertices) :
    ∃ (p : Walk N s x) (q : Walk N x t), p.append q=w := by
  induction w with
  | nil a =>
    have hh : x=a := by simpa [vertices] using h
    subst x
    exact ⟨.nil _,.nil _,rfl⟩
  | cons e w ih =>
    change x∈N.tail e :: w.vertices at h
    rcases List.mem_cons.mp h with hh | hh
    · subst x
      exact ⟨.nil _,.cons e w,rfl⟩
    · obtain ⟨p,q,hpq⟩ := ih hh
      exact ⟨.cons e p,q,congrArg (Walk.cons e) hpq⟩

theorem first_hit (w : Walk N s t) (P : V → Prop) (h : ∃ x∈w.vertices, P x) :
    ∃ x, ∃ p : Walk N s x, P x ∧ p.vertices.Sublist w.vertices ∧
      ∀ a∈p.initial, ¬P a := by
  classical
  induction w with
  | nil a =>
    obtain ⟨x,hx,hP⟩ := h
    have hh : x=a := by simpa [vertices] using hx
    subst x
    exact ⟨a,.nil _,hP,List.Sublist.refl _,by simp [initial]⟩
  | cons e w ih =>
    by_cases hP : P (N.tail e)
    · exact ⟨N.tail e,.nil _,hP,List.Sublist.cons_cons _ (List.nil_sublist _),by simp [initial]⟩
    · obtain ⟨x,hx,hPx⟩ := h
      rcases List.mem_cons.mp hx with hh | hh
      · exact False.elim (hP (hh ▸ hPx))
      · obtain ⟨y,p,hPy,hsub,havoid⟩ := ih ⟨x,hh,hPx⟩
        refine ⟨y,.cons e p,hPy,List.Sublist.cons_cons _ hsub,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with hk | hk
        · exact hk ▸ hP
        · exact havoid a hk

end Walk

namespace Stage
open Split
variable [DecidableEq V]
variable (G : Graph V E)

def edgeWalk {e : E} {a b : V} (h : G.Joins e a b) : UWalk G a b :=
  (Walk.one (direction G e a)).reindex (direction_endpoints h).1 (direction_endpoints h).2

@[simp] theorem edgeWalk_vertices {e : E} {a b : V} (h : G.Joins e a b) :
    (edgeWalk G h).vertices = [a,b] := by
  rw [edgeWalk,Walk.reindex_vertices]
  change [(oriented G).tail (direction G e a),(oriented G).head (direction G e a)] = _
  rw [(direction_endpoints h).1,(direction_endpoints h).2]

theorem avoiding_walk {F : Finset V} {a b : V} (h : ConnectsWithout G F a b) :
    ∃ w : UWalk G a b, ∀ v∈w.vertices, v∉F := by
  rcases h with ⟨h,ha⟩ | ⟨p,hp⟩
  · subst b
    refine ⟨.nil _,?_⟩
    simp [Walk.vertices,ha]
  · refine ⟨ofGraphPath p, fun v hv => ?_⟩
    rw [ofGraphPath_vertices] at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hp i

def OutsideReach (S : Finset V) (x y : V) : Prop :=
  ∃ w : UWalk G x y, ∀ v∈w.vertices, v∉S

noncomputable def Component [Fintype V] (S : Finset V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (OutsideReach G S x)

omit [DecidableEq V] in
@[simp] theorem mem_component [Fintype V] (S : Finset V) (x v : V) :
    v∈Component G S x ↔ OutsideReach G S x v := by
  classical
  simp [Component]

omit [DecidableEq V] in
theorem component_self [Fintype V] {S : Finset V} {x : V} (h : x∉S) :
    x∈Component G S x := by
  refine (mem_component _ _ _ _).mpr ⟨.nil _,?_⟩
  simp [Walk.vertices,h]

omit [DecidableEq V] in
theorem component_outside [Fintype V] {S : Finset V} {x v : V}
    (h : v∈Component G S x) : v∉S := by
  obtain ⟨w,hw⟩ := (mem_component _ _ _ _).mp h
  exact hw v w.end_mem

theorem component_step [Fintype V] {S : Finset V} {x a b : V} {e : E}
    (ha : a∈Component G S x) (hb : b∉S) (he : G.Joins e a b) :
    b∈Component G S x := by
  obtain ⟨w,hw⟩ := (mem_component _ _ _ _).mp ha
  have ha' := component_outside G ha
  refine (mem_component _ _ _ _).mpr ⟨w.append (edgeWalk G he),fun v hv => ?_⟩
  rcases w.append_mem (edgeWalk G he) hv with h | h
  · exact hw _ h
  · rw [edgeWalk_vertices] at h
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ ha'
    · have h' : v=b := by simpa using h
      exact h' ▸ hb

noncomputable def Contacts (S K : Finset V) : Finset V := by
  classical
  exact S.filter fun b => ∃ a∈K, ∃ e : E, G.Joins e a b

omit [DecidableEq V] in
@[simp] theorem mem_contacts (S K : Finset V) (b : V) :
    b∈Contacts G S K ↔ b∈S ∧ ∃ a∈K, ∃ e : E, G.Joins e a b := by
  classical
  simp [Contacts]

theorem first_exit_contact [Fintype V] {S : Finset V} {x y : V}
    (w : UWalk G x y) (hx : x∉S) (hy : y∈S) :
    ∃ b∈Contacts G S (Component G S x), b∈w.vertices := by
  have hy' : y∉Component G S x := fun h => component_outside G h hy
  obtain ⟨e,ha,hb,hv⟩ := w.leaves_set (Component G S x) (component_self G hx) hy'
  have hb' : (oriented G).head e ∈ S := by
    by_contra hn
    exact hb (component_step G ha hn (arc_joins e))
  exact ⟨_,(mem_contacts _ _ _ _).mpr ⟨hb',_,ha,e.1,arc_joins e⟩,hv⟩

theorem outside_component_three_contacts [Fintype V] {S : Finset V} {x : V}
    (hS : 3≤S.card) (hx : x∉S)
    (hc : ∀ X : Finset V, X.card<3 → ∀ a b, a∉X → b∉X → ConnectsWithout G X a b) :
    3≤(Contacts G S (Component G S x)).card := by
  classical
  let R := Contacts G S (Component G S x)
  by_contra hn
  have hR : R.card<3 := Nat.lt_of_not_ge hn
  have hsub : R ⊆ S := fun _ h => ((mem_contacts _ _ _ _).mp h).1
  have hXR : x∉R := fun h => hx (hsub h)
  have hy : ∃ y∈S, y∉R := by
    by_contra hh
    have hSR : S ⊆ R := fun y hy => by by_contra h'; exact hh ⟨y,hy,h'⟩
    have hh' := Finset.card_le_card hSR
    omega
  obtain ⟨y,hy,hYR⟩ := hy
  obtain ⟨w,hw⟩ := avoiding_walk G (hc R hR x y hXR hYR)
  obtain ⟨b,hb,hwb⟩ := first_exit_contact G w hx hy
  exact hw _ hwb hb

theorem interior_contact [Fintype V] {S U : Finset V} {x y : V}
    (w : UWalk G x y) (hx : x∉S) (hy : y∈S)
    (hU : ∀ a∈w.vertices, a∈U) :
    ∃ b∈Contacts G S (Component G S x), b∈U := by
  obtain ⟨b,hb,hw⟩ := first_exit_contact G w hx hy
  exact ⟨b,hb,hU _ hw⟩

#print axioms outside_component_three_contacts
#print axioms interior_contact

end Stage
end Kuratowski.UnitRouting
