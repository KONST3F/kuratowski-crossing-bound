import Kuratowski.Graph
import Kuratowski.UnitRouting

namespace Kuratowski.UnitRouting.Split

universe u v
variable {V : Type u} {E : Type v}

abbrev Node (V : Type u) := Fin 2 ⊕ (V × Bool)
abbrev Arc [DecidableEq V] (A B : Finset V) (E : Type v) :=
  A ⊕ (B ⊕ (V ⊕ (E × Bool)))

def source : Node V := .inl 0
def sink : Node V := .inl 1
def before (v : V) : Node V := .inr (v, false)
def after (v : V) : Node V := .inr (v, true)

def oriented (G : Graph V E) : Network V (E × Bool) :=
  ⟨fun (e,b) => if b then (G.ends e).2 else (G.ends e).1,
   fun (e,b) => if b then (G.ends e).1 else (G.ends e).2⟩

abbrev UWalk (G : Graph V E) := Walk (oriented G)

section
variable [DecidableEq V] {A B : Finset V}

def enter (a : A) : Arc A B E := .inl a
def leave (b : B) : Arc A B E := .inr (.inl b)
def gate (v : V) : Arc A B E := .inr (.inr (.inl v))
def move (e : E × Bool) : Arc A B E := .inr (.inr (.inr e))

def network (G : Graph V E) (A B : Finset V) : Network (Node V) (Arc A B E) where
  tail e := match e with
    | .inl _ => source
    | .inr (.inl b) => after b
    | .inr (.inr (.inl v)) => before v
    | .inr (.inr (.inr e)) => after ((oriented G).tail e)
  head e := match e with
    | .inl a => before a
    | .inr (.inl _) => sink
    | .inr (.inr (.inl v)) => after v
    | .inr (.inr (.inr e)) => before ((oriented G).head e)

def owner (G : Graph V E) : Arc A B E → V
  | .inl a => a
  | .inr (.inl b) => b
  | .inr (.inr (.inl v)) => v
  | .inr (.inr (.inr e)) => (oriented G).tail e

variable {G : Graph V E}

def liftAux : {a b : V} → UWalk G a b →
    Walk (network G A B) (before a) (after b)
  | _, _, .nil a => .cons (gate a) (.nil _)
  | _, _, .cons e w =>
      .cons (gate ((oriented G).tail e)) (.cons (move e) (liftAux w))

def exitWalk (b : B) : Walk (network G A B) (after b) sink :=
  .cons (leave b) (.nil _)

def liftWalk (a : A) (b : B) (w : UWalk G a b) :
    Walk (network G A B) source sink :=
  .cons (enter a) ((liftAux w).append (exitWalk b))

variable [DecidableEq E]

private theorem append_edges {T : Type _} {C : Type _} [DecidableEq C]
    {N : Network T C} {a b c : T} (p : Walk N a b) (q : Walk N b c) :
    (p.append q).edges = p.edges ∪ q.edges := by
  induction p with
  | nil a => simp [Walk.append, Walk.edges]
  | cons e p ih =>
    change insert e (p.append q).edges = insert e p.edges ∪ q.edges
    rw [ih]
    ext x
    simp

private theorem first_mem {T : Type _} {C : Type _}
    {N : Network T C} {a b : T} (p : Walk N a b) : a ∈ p.vertices := by
  cases p <;> simp [Walk.vertices]

private theorem last_mem {T : Type _} {C : Type _}
    {N : Network T C} {a b : T} (p : Walk N a b) : b ∈ p.vertices := by
  induction p with
  | nil a => simp [Walk.vertices]
  | cons e p ih => exact List.mem_cons_of_mem _ ih

theorem liftAux_owner {a b : V} (w : UWalk G a b) (e : Arc A B E)
    (he : e ∈ (liftAux (A:=A) (B:=B) w).edges) : owner G e ∈ w.vertices := by
  induction w with
  | nil a =>
    have h : e=gate a := by
      simpa [liftAux,Walk.edges] using he
    subst e
    simp [owner,gate,Walk.vertices]
  | cons f w ih =>
    change e ∈ insert (gate ((oriented G).tail f)) (insert (move f) (liftAux w).edges) at he
    rcases Finset.mem_insert.mp he with h | h
    · subst e
      exact List.mem_cons_self
    · rcases Finset.mem_insert.mp h with h | h
      · subst e
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem liftWalk_owner (a : A) (b : B) (w : UWalk G a b) (e : Arc A B E)
    (he : e ∈ (liftWalk a b w).edges) : owner G e ∈ w.vertices := by
  change e ∈ insert (enter a) ((liftAux w).append (exitWalk b)).edges at he
  rw [append_edges] at he
  rcases Finset.mem_insert.mp he with h | h
  · subst e
    exact first_mem w
  · rcases Finset.mem_union.mp h with h | h
    · exact liftAux_owner w e h
    · have h' : e=leave b := by simpa [exitWalk,Walk.edges] using h
      subst e
      exact last_mem w

private theorem walk_meets_cut {T C : Type _} [DecidableEq T] [DecidableEq C]
    {N : Network T C} {a b : T} (w : Walk N a b) (S : Finset T)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ e ∈ w.edges, N.tail e ∈ S ∧ N.head e ∉ S := by
  induction w with
  | nil x => exact False.elim (hb ha)
  | cons e w ih =>
    by_cases h : N.head e ∈ S
    · obtain ⟨f,hf,hl,hr⟩ := ih h hb
      exact ⟨f,Finset.mem_insert_of_mem hf,hl,hr⟩
    · exact ⟨e,Finset.mem_insert_self _ _,ha,h⟩

def Escape (G : Graph V E) (A B : Finset V) (q : ℕ) : Prop :=
  ∀ X : Finset V, X.card < q →
    ∃ (a : A) (b : B) (p : UWalk G a b), ∀ v ∈ p.vertices, v ∉ X

theorem min_cut_of_escape [Fintype V] [Fintype E] {q : ℕ}
    (h : Escape G A B q) (S : Finset (Node V)) (hs : source ∈ S) (ht : sink ∉ S) :
    q ≤ (outgoing (network G A B) S).card := by
  classical
  by_contra hn
  let X := (outgoing (network G A B) S).image (owner G)
  have hc : X.card < q := Finset.card_image_le.trans_lt (Nat.lt_of_not_ge hn)
  obtain ⟨a,b,w,hw⟩ := h X hc
  obtain ⟨e,he,hl,hr⟩ := walk_meets_cut (liftWalk a b w) S hs ht
  have hex : e ∈ outgoing (network G A B) S := (mem_outgoing _ _ _).mpr ⟨hl,hr⟩
  exact hw (owner G e) (liftWalk_owner a b w e he) (Finset.mem_image_of_mem _ hex)

def projectOne : Node V → Option V
  | .inl _ => none
  | .inr (_, false) => none
  | .inr (v, true) => some v

def project (vs : List (Node V)) : List V := vs.filterMap projectOne

omit [DecidableEq V] in
@[simp] theorem project_before (v : V) : projectOne (before v) = none := rfl
omit [DecidableEq V] in
@[simp] theorem project_after (v : V) : projectOne (after v) = some v := rfl
omit [DecidableEq V] in
@[simp] theorem project_source : projectOne (source : Node V) = none := rfl
omit [DecidableEq V] in
@[simp] theorem project_sink : projectOne (sink : Node V) = none := rfl

omit [DecidableEq V] in
theorem project_spec (x : Node V) (v : V) :
    projectOne x = some v ↔ x = after v := by
  rcases x with a | ⟨x,b⟩
  · simp [projectOne,after]
  · cases b <;> simp [projectOne,after]

omit [DecidableEq V] in
theorem mem_project (vs : List (Node V)) (v : V) :
    v ∈ project vs ↔ after v ∈ vs := by
  simp [project,List.mem_filterMap,project_spec]

omit [DecidableEq V] in
theorem project_nodup (vs : List (Node V)) (h : vs.Nodup) :
    (project vs).Nodup := by
  induction vs with
  | nil => simp [project]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    cases hp : projectOne x with
    | none => simpa [project,hp] using ih hxs
    | some v =>
      have he := (project_spec x v).mp hp
      have hh : v ∉ project xs := fun hmem => hx (he ▸ (mem_project xs v).mp hmem)
      simpa [project,hp] using List.nodup_cons.mpr ⟨hh,ih hxs⟩

abbrev Exit (G : Graph V E) (A B : Finset V) :=
  Σ (a : A) (b : B), UWalk G a b

def Exit.vertices (p : Exit G A B) : List V := p.2.2.vertices

omit [DecidableEq E] in
private theorem tail_ne_sink (e : Arc A B E) :
    (network G A B).tail e ≠ sink := by
  rcases e with a | b | x | e <;> simp [network,source,sink,before,after]

omit [DecidableEq E] in
private theorem at_sink_vertices {u z : Node V} (w : Walk (network G A B) u z)
    (hu : u = sink) : w.vertices = [sink] := by
  cases w with
  | nil a => simp [Walk.vertices,hu]
  | cons e w => exact False.elim (tail_ne_sink e hu)

omit [DecidableEq E] in
private theorem inner_decode {u z : Node V} (w : Walk (network G A B) u z)
    (hz : z=sink) :
    (∀ a, u=before a → ∃ (b : B) (p : UWalk G a b), p.vertices=project w.vertices) ∧
    (∀ a, u=after a → ∃ (b : B) (p : UWalk G a b), p.vertices=project w.vertices) := by
  induction w with
  | nil x =>
    constructor <;> intro a h <;> rw [hz] at h <;> simp [sink,before,after] at h
  | cons e w ih =>
    obtain ⟨pre,post⟩ := ih hz
    rcases e with a | b | v | f
    · constructor <;> intro a' h <;> simp [network,source,before,after] at h
    · constructor
      · intro a h
        simp [network,before,after] at h
      · intro a ha
        have h : (b : V) = a := by simpa [network,after] using ha
        subst a
        refine ⟨b,.nil _,?_⟩
        change ([↑b] : List V) = project (after (↑b : V) :: w.vertices)
        rw [at_sink_vertices w rfl]
        rfl
    · constructor
      · intro a ha
        have h : v=a := by simpa [network,before] using ha
        subst a
        obtain ⟨b,p,hp⟩ := post v rfl
        refine ⟨b,p,?_⟩
        change p.vertices = project (before v :: w.vertices)
        rw [hp]
        rfl
      · intro a h
        simp [network,before,after] at h
    · constructor
      · intro a h
        simp [network,before,after] at h
      · intro a ha
        have h : (oriented G).tail f=a := by simpa [network,after] using ha
        subst a
        obtain ⟨b,p,hp⟩ := pre ((oriented G).head f) rfl
        refine ⟨b,.cons f p,?_⟩
        change ((oriented G).tail f :: p.vertices) =
          project (after ((oriented G).tail f) :: w.vertices)
        rw [hp]
        rfl

omit [DecidableEq E] in
private theorem source_decode {u z : Node V} (w : Walk (network G A B) u z)
    (hu : u=source) (hz : z=sink) : ∃ p : Exit G A B, p.vertices = project w.vertices := by
  cases w with
  | nil x =>
    have h : (source : Node V) = sink := hu.symm.trans hz
    simp [source,sink] at h
  | cons e w =>
    rcases e with a | b | v | f
    · obtain ⟨b,p,hp⟩ := (inner_decode w hz).1 a rfl
      refine ⟨⟨a,b,p⟩,?_⟩
      change p.vertices = project (source :: w.vertices)
      rw [hp]
      rfl
    · simp [network,source,after] at hu
    · simp [network,source,before] at hu
    · simp [network,source,after] at hu

noncomputable def decode (w : Walk (network G A B) source sink) : Exit G A B :=
  Classical.choose (source_decode w rfl rfl)

omit [DecidableEq E] in
theorem decode_vertices (w : Walk (network G A B) source sink) :
    (decode w).vertices = project w.vertices :=
  Classical.choose_spec (source_decode w rfl rfl)

omit [DecidableEq E] in
private theorem eq_gate_of_head (e : Arc A B E) (v : V)
    (h : (network G A B).head e = after v) : e=gate v := by
  rcases e with a | b | x | e
  · simp [network,before,after] at h
  · simp [network,sink,after] at h
  · have hh : x=v := by simpa [network,after] using h
    subst x
    rfl
  · simp [network,before,after] at h

theorem gate_of_post_mem {u z : Node V} (w : Walk (network G A B) u z) (v : V)
    (hu : u≠after v) (hv : after v ∈ w.vertices) : gate v ∈ w.edges := by
  induction w with
  | nil x => exact False.elim (hu (by simpa [Walk.vertices,eq_comm] using hv))
  | cons e w ih =>
    change after v ∈ (network G A B).tail e :: w.vertices at hv
    rcases List.mem_cons.mp hv with h | h
    · exact False.elim (hu h.symm)
    · apply Finset.mem_insert.mpr
      by_cases he : (network G A B).head e = after v
      · exact Or.inl (eq_gate_of_head e v he).symm
      · exact Or.inr (ih he h)

theorem gate_of_decoded_mem (w : Walk (network G A B) source sink) (v : V)
    (hv : v ∈ (decode w).vertices) : gate v ∈ w.edges := by
  rw [decode_vertices, mem_project] at hv
  exact gate_of_post_mem w v (by simp [source,after]) hv

def VertexDisjoint (p r : Exit G A B) : Prop :=
  ∀ v, v ∈ p.vertices → v ∉ r.vertices

theorem exits_of_escape [Fintype V] [Fintype E] {q : ℕ} (h : Escape G A B q) :
    ∃ paths : List (Exit G A B), paths.length=q ∧
      (∀ w ∈ paths, w.vertices.Nodup) ∧ paths.Pairwise VertexDisjoint := by
  classical
  obtain ⟨ps,hq,hn,hd⟩ := disjoint_paths_of_min_cut (network G A B) source sink q
    (min_cut_of_escape h)
  refine ⟨ps.map decode,by simpa using hq,?_,?_⟩
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    rw [decode_vertices]
    exact project_nodup _ (hn _ hw)
  · apply List.pairwise_map.mpr
    apply hd.imp
    intro w r hwr v hv1 hv2
    exact (Finset.disjoint_left.mp hwr) (gate_of_decoded_mem w v hv1)
      (gate_of_decoded_mem r v hv2)

#print axioms min_cut_of_escape
#print axioms exits_of_escape

end
end Kuratowski.UnitRouting.Split
