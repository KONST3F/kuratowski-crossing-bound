import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! A finite unit-arc augmentation argument; no Menger or max-flow imports. -/
namespace Kuratowski.UnitRouting

open scoped BigOperators

universe u v
structure Network (V : Type u) (E : Type v) where
  tail : E → V
  head : E → V

variable {V : Type u} {E : Type v}

inductive Walk (N : Network V E) : V → V → Type (max u v)
  | nil (x : V) : Walk N x x
  | cons {t : V} (e : E) (rest : Walk N (N.head e) t) : Walk N (N.tail e) t

namespace Walk
variable {N : Network V E} {s t : V}

def vertices : {s t : V} → Walk N s t → List V
  | _, _, .nil x => [x]
  | _, _, .cons e w => N.tail e :: vertices w

def edges [DecidableEq E] : {s t : V} → Walk N s t → Finset E
  | _, _, .nil _ => ∅
  | _, _, .cons e w => insert e (edges w)

def append {z : V} : {s t : V} → Walk N s t → Walk N t z → Walk N s z
  | _, _, .nil _, q => q
  | _, _, .cons e w, q => .cons e (append w q)

def one (e : E) : Walk N (N.tail e) (N.head e) := .cons e (.nil _)

private theorem suffix {y : V} (w : Walk N s t)
    (hy : y ∈ w.vertices) (hn : w.vertices.Nodup) :
    ∃ q : Walk N y t, q.vertices.Nodup := by
  induction w with
  | nil x =>
    have h : y = x := by simpa [vertices] using hy
    subst y
    exact ⟨.nil _, hn⟩
  | cons e w ih =>
    change y ∈ N.tail e :: w.vertices at hy
    rcases List.mem_cons.mp hy with h | h
    · subst y
      exact ⟨.cons e w, hn⟩
    · exact ih h (List.nodup_cons.mp hn).2

theorem exists_simple (w : Walk N s t) : ∃ q : Walk N s t, q.vertices.Nodup := by
  classical
  induction w with
  | nil x => exact ⟨.nil x, by simp [vertices]⟩
  | cons e w ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases h : N.tail e ∈ q.vertices
    · exact q.suffix h hq
    · exact ⟨.cons e q, List.nodup_cons.mpr ⟨h,hq⟩⟩

theorem tail_mem [DecidableEq E] (w : Walk N s t) {e : E}
    (h : e ∈ w.edges) : N.tail e ∈ w.vertices := by
  induction w with
  | nil x => simp [edges] at h
  | cons a w ih =>
    rcases Finset.mem_insert.mp h with h | h
    · subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem head_mem [DecidableEq E] (w : Walk N s t) {e : E}
    (h : e ∈ w.edges) : N.head e ∈ w.vertices := by
  have first_mem {x y : V} (w : Walk N x y) : x ∈ w.vertices := by
    cases w <;> simp [vertices]
  induction w with
  | nil x => simp [edges] at h
  | cons a w ih =>
    rcases Finset.mem_insert.mp h with h | h
    · subst e
      exact List.mem_cons_of_mem _ (first_mem w)
    · exact List.mem_cons_of_mem _ (ih h)

end Walk

section Finite
variable [DecidableEq V] [DecidableEq E]

def atom (s x : V) : ℤ := if x = s then 1 else 0
def arcFlux (N : Network V E) (e : E) (x : V) : ℤ :=
  atom (N.tail e) x - atom (N.head e) x
def flux (N : Network V E) (F : Finset E) (x : V) : ℤ :=
  ∑ e ∈ F, arcFlux N e x

def Flow (N : Network V E) (s t : V) (q : ℕ) (F : Finset E) : Prop :=
  ∀ x, flux N F x = (q : ℤ) * (atom s x - atom t x)

def residual (N : Network V E) (F : Finset E) : Network V E where
  tail e := if e ∈ F then N.head e else N.tail e
  head e := if e ∈ F then N.tail e else N.head e

def toggle (F W : Finset E) : Finset E := (F \ W) ∪ (W \ F)

private theorem toggle_insert (F W : Finset E) {e : E} (he : e ∉ W) :
    toggle F (insert e W) = if e ∈ F then (toggle F W).erase e else insert e (toggle F W) := by
  ext a
  by_cases ha : a=e
  · subst a
    by_cases h : e∈F <;> simp [toggle, h, he]
  · by_cases h : e∈F <;> simp [toggle, h, ha]

theorem flux_walk (N : Network V E) {s t : V} (w : Walk N s t)
    (hn : w.vertices.Nodup) (x : V) :
    flux N w.edges x = atom s x - atom t x := by
  induction w with
  | nil a => simp [Walk.edges, flux]
  | cons e w ih =>
    have hh := List.nodup_cons.mp hn
    have he : e ∉ w.edges := fun h => hh.1 (w.tail_mem h)
    change flux N (insert e w.edges) x = _
    rw [flux, Finset.sum_insert he]
    have h := ih hh.2
    unfold flux at h
    unfold arcFlux at h ⊢
    omega

theorem flux_toggle_walk (N : Network V E) (F : Finset E) {s t : V}
    (w : Walk (residual N F) s t) (hn : w.vertices.Nodup) (x : V) :
    flux N (toggle F w.edges) x = flux N F x + (atom s x - atom t x) := by
  induction w with
  | nil a => simp [Walk.edges, toggle]
  | cons e w ih =>
    have hh := List.nodup_cons.mp hn
    have he : e ∉ w.edges := fun h => hh.1 (w.tail_mem h)
    change flux N (toggle F (insert e w.edges)) x = _
    rw [toggle_insert F w.edges he]
    have h := ih hh.2
    by_cases ef : e ∈ F
    · have ef' : e ∈ toggle F w.edges := by simp [toggle, ef, he]
      have hsum : flux N ((toggle F w.edges).erase e) x + arcFlux N e x
                    = flux N (toggle F w.edges) x :=
        Finset.sum_erase_add (toggle F w.edges) (fun a => arcFlux N a x) ef'
      have hta : atom ((residual N F).tail e) x = atom (N.head e) x := by
        simp [residual, ef]
      have hhe : atom ((residual N F).head e) x = atom (N.tail e) x := by
        simp [residual, ef]
      simp only [ef, ite_true, hta]
      rw [hhe] at h
      unfold arcFlux at hsum
      omega
    · have ef' : e ∉ toggle F w.edges := by simp [toggle, ef, he]
      have hsum : flux N (insert e (toggle F w.edges)) x =
                  arcFlux N e x + flux N (toggle F w.edges) x :=
        Finset.sum_insert ef'
      have hta : atom ((residual N F).tail e) x = atom (N.tail e) x := by
        simp [residual, ef]
      have hhe : atom ((residual N F).head e) x = atom (N.head e) x := by
        simp [residual, ef]
      simp only [ef, ite_false, hta]
      rw [hhe] at h
      unfold arcFlux at hsum
      omega

def memberValue (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

private theorem sum_atom (S : Finset V) (x : V) :
    (∑ a ∈ S, atom x a) = memberValue S x := by
  exact Finset.sum_ite_eq' S x (fun _ => (1 : ℤ))

omit [DecidableEq E] in
theorem flux_cut (N : Network V E) (F : Finset E) (S : Finset V) :
    ∑ x ∈ S, flux N F x
      = ∑ e ∈ F, (memberValue S (N.tail e) - memberValue S (N.head e)) := by
  unfold flux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold arcFlux
  rw [Finset.sum_sub_distrib, sum_atom, sum_atom]

omit [DecidableEq E] in
theorem flow_cut (N : Network V E) {s t : V} {q : ℕ} {F : Finset E}
    (h : Flow N s t q F) (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    (∑ x ∈ S, flux N F x) = q := by
  unfold Flow at h
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_atom, sum_atom]
  simp [memberValue, hs, ht]

def outgoing [Fintype E] (N : Network V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => N.tail e ∈ S ∧ N.head e ∉ S

omit [DecidableEq E] in
@[simp] theorem mem_outgoing [Fintype E] (N : Network V E) (S : Finset V) (e : E) :
    e ∈ outgoing N S ↔ N.tail e ∈ S ∧ N.head e ∉ S := by simp [outgoing]

def Closed (N : Network V E) (S : Finset V) : Prop :=
  ∀ e, N.tail e ∈ S → N.head e ∈ S

theorem residual_cut_count [Fintype E] (N : Network V E) (F : Finset E) (S : Finset V)
    (hclosed : Closed (residual N F) S) :
    (∑ x ∈ S, flux N F x) = (outgoing N S).card := by
  have sub : outgoing N S ⊆ F := by
    intro e he
    obtain ⟨hl,hr⟩ := (mem_outgoing N S e).mp he
    by_contra hf
    have hx : (residual N F).tail e ∈ S := by simpa [residual,hf] using hl
    have hy := hclosed e hx
    exact hr (by simpa [residual,hf] using hy)
  have no_in {e : E} (hf : e ∈ F) (hr : N.head e ∈ S) : N.tail e ∈ S := by
    have hx : (residual N F).tail e ∈ S := by simpa [residual,hf] using hr
    have hy := hclosed e hx
    simpa [residual,hf] using hy
  have heq : F.filter (fun e => e ∈ outgoing N S) = outgoing N S := by
    ext e
    simpa only [Finset.mem_filter] using
      (show (e ∈ F ∧ e ∈ outgoing N S) ↔ e ∈ outgoing N S
        from ⟨And.right, fun h => ⟨sub h, h⟩⟩)
  rw [flux_cut]
  calc
    _ = ∑ e ∈ F, (if e ∈ outgoing N S then 1 else 0 : ℤ) := by
      apply Finset.sum_congr rfl
      intro e hf
      by_cases hl : N.tail e ∈ S
      · by_cases hr : N.head e ∈ S <;> simp [memberValue, hl, hr]
      · have hr : N.head e ∉ S := fun hr => hl (no_in hf hr)
        simp [memberValue, hl, hr]
    _ = ∑ _e ∈ F.filter (fun e => e ∈ outgoing N S), (1 : ℤ) :=
      (Finset.sum_filter (fun e => e ∈ outgoing N S) (fun _ => (1 : ℤ))).symm
    _ = _ := by rw [heq]; simp

noncomputable def reachable [Fintype V] (N : Network V E) (s : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => Nonempty (Walk N s v)

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_reachable [Fintype V] (N : Network V E) (s v : V) :
    v ∈ reachable N s ↔ Nonempty (Walk N s v) := by
  classical
  simp [reachable]

omit [DecidableEq V] [DecidableEq E] in
theorem reachable_self [Fintype V] (N : Network V E) (s : V) :
    s ∈ reachable N s :=
  (mem_reachable N s s).mpr ⟨.nil _⟩

omit [DecidableEq V] [DecidableEq E] in
theorem reachable_closed [Fintype V] (N : Network V E) (s : V) :
    Closed N (reachable N s) := by
  intro e he
  obtain ⟨w⟩ := (mem_reachable N s _).mp he
  exact (mem_reachable N s _).mpr ⟨w.append (Walk.one e)⟩

theorem augment_or_cut [Fintype V] [Fintype E] (N : Network V E) {s t : V}
    {q : ℕ} {F : Finset E} (h : Flow N s t q F) :
    (∃ F', Flow N s t (q+1) F') ∨
      ∃ S, s ∈ S ∧ t ∉ S ∧ (outgoing N S).card = q := by
  classical
  by_cases hp : Nonempty (Walk (residual N F) s t)
  · obtain ⟨w⟩ := hp
    obtain ⟨p,hp⟩ := w.exists_simple
    left
    refine ⟨toggle F p.edges, fun x => ?_⟩
    rw [flux_toggle_walk N F p hp, h, Nat.cast_succ, add_mul, one_mul]
  · right
    let S := reachable (residual N F) s
    have hs : s ∈ S := reachable_self _ _
    have ht : t ∉ S := fun hh => hp ((mem_reachable _ _ _).mp hh)
    refine ⟨S,hs,ht,?_⟩
    have h₁ := residual_cut_count N F S (reachable_closed _ _)
    have h₂ := flow_cut N h S hs ht
    omega

theorem flow_exists_of_min_cut [Fintype V] [Fintype E] (N : Network V E) (s t : V)
    (q : ℕ) (hcut : ∀ S : Finset V, s ∈ S → t ∉ S → q ≤ (outgoing N S).card) :
    ∃ F : Finset E, Flow N s t q F := by
  induction q with
  | zero => exact ⟨∅, by simp [Flow,flux]⟩
  | succ q ih =>
    obtain ⟨F,hF⟩ := ih (fun S hs ht => (Nat.le_succ q).trans (hcut S hs ht))
    rcases augment_or_cut N hF with h | ⟨S,hs,ht,hS⟩
    · exact h
    · have h := hcut S hs ht
      omega

#print axioms flux_toggle_walk
#print axioms residual_cut_count
#print axioms augment_or_cut
#print axioms flow_exists_of_min_cut

def active (N : Network V E) (F : Finset E) : Network V ↥F where
  tail e := N.tail e.1
  head e := N.head e.1

def Walk.forget {N : Network V E} {F : Finset E} :
    {s t : V} → Walk (active N F) s t → Walk N s t
  | _, _, .nil x => .nil x
  | _, _, .cons e w => .cons e.1 (forget w)

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem Walk.forget_vertices {N : Network V E} {F : Finset E} {s t : V}
    (w : Walk (active N F) s t) : w.forget.vertices = w.vertices := by
  induction w with
  | nil x => rfl
  | cons e w ih =>
    change N.tail e.1 :: w.forget.vertices = N.tail e.1 :: w.vertices
    rw [ih]

omit [DecidableEq V] in
theorem Walk.forget_edges_subset {N : Network V E} {F : Finset E} {s t : V}
    (w : Walk (active N F) s t) : w.forget.edges ⊆ F := by
  induction w with
  | nil x => exact Finset.empty_subset _
  | cons e w ih =>
    intro a ha
    change a ∈ insert e.1 w.forget.edges at ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact h ▸ e.2
    · exact ih h

theorem extract_path [Fintype V] (N : Network V E) {s t : V} {q : ℕ} {F : Finset E}
    (h : Flow N s t (q+1) F) :
    ∃ p : Walk N s t, p.vertices.Nodup ∧ p.edges ⊆ F ∧ Flow N s t q (F \ p.edges) := by
  classical
  have hr : Nonempty (Walk (active N F) s t) := by
    by_contra hp
    let S := reachable (active N F) s
    have hs : s ∈ S := reachable_self _ _
    have ht : t ∉ S := fun hh => hp ((mem_reachable _ _ _).mp hh)
    have hsum : (∑ x ∈ S, flux N F x) ≤ 0 := by
      rw [flux_cut]
      apply Finset.sum_nonpos
      intro e he
      by_cases hl : N.tail e ∈ S
      · have hh : N.head e ∈ S := reachable_closed (active N F) s ⟨e,he⟩ hl
        simp [memberValue,hl,hh]
      · by_cases hh : N.head e ∈ S <;> simp [memberValue,hl,hh]
    have := flow_cut N h S hs ht
    omega
  obtain ⟨r⟩ := hr
  obtain ⟨w,hw⟩ := r.exists_simple
  let p := w.forget
  have hpn : p.vertices.Nodup := by simpa [p] using hw
  have hsub : p.edges ⊆ F := w.forget_edges_subset
  refine ⟨p,hpn,hsub,fun x => ?_⟩
  have hsum : flux N (F \ p.edges) x + flux N p.edges x = flux N F x :=
    Finset.sum_sdiff hsub
  rw [flux_walk N p hpn, h x, Nat.cast_succ, add_mul, one_mul] at hsum
  omega

theorem disjoint_paths_of_flow [Fintype V] (N : Network V E) (s t : V) (q : ℕ)
    {F : Finset E} (h : Flow N s t q F) :
    ∃ paths : List (Walk N s t), paths.length = q ∧
      (∀ w ∈ paths, w.vertices.Nodup ∧ w.edges ⊆ F) ∧
      paths.Pairwise (fun x y => Disjoint x.edges y.edges) := by
  induction q generalizing F with
  | zero => exact ⟨[], by simp⟩
  | succ q ih =>
    obtain ⟨p, hp, hsub, hrest⟩ := extract_path N h
    obtain ⟨ps, hq, hps, hd⟩ := ih hrest
    refine ⟨p :: ps, by simpa only [List.length_cons] using congrArg (· + 1) hq, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with hh | hh
      · subst w
        exact ⟨hp,hsub⟩
      · obtain ⟨hn,hs⟩ := hps w hh
        exact ⟨hn, fun e he => (Finset.mem_sdiff.mp (hs he)).1⟩
    · refine List.pairwise_cons.mpr ⟨fun w hw => ?_,hd⟩
      exact Finset.disjoint_left.mpr fun e he hew => (Finset.mem_sdiff.mp ((hps w hw).2 hew)).2 he

theorem disjoint_paths_of_min_cut [Fintype V] [Fintype E] (N : Network V E) (s t : V)
    (q : ℕ) (hcut : ∀ S : Finset V, s ∈ S → t ∉ S → q ≤ (outgoing N S).card) :
    ∃ paths : List (Walk N s t), paths.length = q ∧
      (∀ w ∈ paths, w.vertices.Nodup) ∧
      paths.Pairwise (fun x y => Disjoint x.edges y.edges) := by
  obtain ⟨F,hF⟩ := flow_exists_of_min_cut N s t q hcut
  obtain ⟨paths,hq,hw,hd⟩ := disjoint_paths_of_flow N s t q hF
  exact ⟨paths,hq, fun w hw' => (hw w hw').1,hd⟩

#print axioms extract_path
#print axioms disjoint_paths_of_min_cut

end Finite
end Kuratowski.UnitRouting
