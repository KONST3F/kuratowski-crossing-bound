import CoreShortcut

/-! The exact Mode II witness excluding a same-complement-class exterior
path once two genuine same-class chords are present. -/
namespace Kuratowski.CoreBridges.ModeII

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev U := Fin 3 ⊕ Fin 3
abbrev J := Fin 3 × Fin 3
abbrev CEdge := J ⊕ Fin 3
abbrev K := Kind.K5.Edge

private instance : DecidableEq K := fun a b =>
  if h : a.val=b.val then isTrue (Subtype.ext h)
  else isFalse (fun g => h (congrArg Subtype.val g))

def endsExtra (i : Fin 3) : U × U :=
  if i==0 then (.inl 0,.inl 1)
  else if i==1 then (.inl 1,.inl 2) else (.inr 0,.inr 1)

def compressed : Graph U CEdge :=
  ⟨Sum.elim (fun e => (.inl e.1,.inr e.2)) endsExtra⟩

def branchAt (b : Fin 5) : U :=
  if b==0 then .inl 0 else if b==1 then .inl 1 else if b==2 then .inl 2
  else if b==3 then .inr 0 else .inr 1

theorem branchAt_inj : Function.Injective branchAt := by
  change ∀ a b, branchAt a = branchAt b → a=b
  decide

def row (j : K) : List U :=
  if j.val==((0,2) : Fin 5 × Fin 5) then [branchAt 0,.inr 2,branchAt 2]
  else [branchAt j.val.1,branchAt j.val.2]

def len (j : K) : Nat := (row j).length-1
def vertexAt (j : K) (i : Fin (len j+1)) : U := (row j)[i.val]?.getD (.inl 0)

def token : U → U → CEdge
  | .inl a,.inr d => .inl (a,d)
  | .inr d,.inl a => .inl (a,d)
  | .inl a,.inl b => .inr (if a==0 || b==0 then 0 else 1)
  | .inr _,.inr _ => .inr 2

def edgeAt (j : K) (i : Fin (len j)) : CEdge :=
  token (vertexAt j i.castSucc) (vertexAt j i.succ)

theorem len_pos : ∀ j : K, 0<len j := by decide
theorem len_short : ∀ j : K, len j≤2 := by decide
theorem ends_first : ∀ j : K, vertexAt j 0=branchAt j.val.1 := by decide
theorem ends_last : ∀ j : K, vertexAt j (Fin.last (len j))=branchAt j.val.2 := by decide
theorem vertex_inj : ∀ (j : K) (i l : Fin (len j+1)), vertexAt j i=vertexAt j l → i=l := by decide
theorem token_inj : ∀ (j : K) (i l : Fin (len j)), edgeAt j i=edgeAt j l → i=l := by decide

private instance decJoins (J₀ : Graph U CEdge) (e : CEdge) (a b : U) : Decidable (J₀.Joins e a b) :=
  inferInstanceAs (Decidable ((J₀.ends e)=(a,b) ∨ (J₀.ends e)=(b,a)))

theorem adjacent : ∀ (j : K) (i : Fin (len j)),
    compressed.Joins (edgeAt j i) (vertexAt j i.castSucc) (vertexAt j i.succ) := by decide

def wire (j : K) : compressed.Path (branchAt j.val.1) (branchAt j.val.2) where
  length := len j
  positive := len_pos j
  vertex := ⟨vertexAt j,vertex_inj j⟩
  edge := ⟨edgeAt j,token_inj j⟩
  first := ends_first j
  last := ends_last j
  adjacent := adjacent j

theorem avoid_branch : ∀ (j : K) (b : Fin 5) (i : Fin (len j+1)),
    i≠0 → i≠Fin.last (len j) → vertexAt j i≠branchAt b := by decide

theorem separate_interiors : ∀ (j l : K) (i : Fin (len j+1)) (h : Fin (len l+1)),
    j≠l → i≠0 → i≠Fin.last (len j) → h≠0 → h≠Fin.last (len l) →
    vertexAt j i≠vertexAt l h := by decide

theorem separate_edges : ∀ (j l : K) (i : Fin (len j)) (h : Fin (len l)),
    j≠l → edgeAt j i≠edgeAt l h := by decide

def witness : Subdivision Kind.K5.graph compressed where
  branch := ⟨branchAt,branchAt_inj⟩
  wire := wire
  interior_avoids_branch := fun j b ⟨i,h₁,h₂,hn⟩ => avoid_branch j b i h₁ h₂ hn
  internal_disjoint := fun j l h x ⟨i,h₁,h₂,he⟩ ⟨q,h₃,h₄,he'⟩ =>
    separate_interiors j l i q h h₁ h₂ h₃ h₄ (he.trans he'.symm)
  edge_disjoint := fun j l hj =>
    Finset.disjoint_left.mpr fun e he hl => by
      obtain ⟨i,hi⟩ := ((wire j).mem_edges e).mp he
      obtain ⟨q,hq⟩ := ((wire l).mem_edges e).mp hl
      exact separate_edges j l i q hj (hi.trans hq.symm)

def oldUsed (e : J) : Prop := e.2≠2 ∨ e.1≠1

def used : CEdge → Prop
  | .inl e => oldUsed e
  | .inr _ => True

private instance decOldUsed (e : J) : Decidable (oldUsed e) :=
  inferInstanceAs (Decidable (e.2≠2 ∨ e.1≠1))
private instance decUsed (e : CEdge) : Decidable (used e) := by
  cases e <;> unfold used <;> infer_instance

theorem table_support : ∀ e : CEdge, (∃ (j : K) (i : Fin (len j)), edgeAt j i=e) ↔ used e := by
  decide

theorem exact_support (e : CEdge) : e∈witness.edges ↔ used e := by
  simp only [Subdivision.mem_edges,Graph.Path.mem_edges]
  exact table_support e


universe u v
variable {V₀ : Type u} {E₀ : Type v} {G₀ : Graph V₀ E₀}

abbrev Order := Fin 3 ↪ Fin 3

def nodeMap (opposite : Bool) (a d : Order) : U → U :=
  if opposite then Sum.elim (fun i => .inr (a i)) (fun i => .inl (d i))
  else Sum.elim (fun i => .inl (a i)) (fun i => .inr (d i))

theorem nodeMap_inj (opposite : Bool) (a d : Order) :
    Function.Injective (nodeMap opposite a d) := by
  cases opposite <;> rintro (i|i) (j|j) h <;> simp [nodeMap] at h <;>
    (subst j; rfl)

def oldId (opposite : Bool) (a d : Order) (e : J) : J :=
  if opposite then (d e.2,a e.1) else (a e.1,d e.2)

theorem oldId_inj (opposite : Bool) (a d : Order) :
    Function.Injective (oldId opposite a d) := by
  cases opposite <;> intro i j h
  · exact Prod.ext (a.injective (congrArg Prod.fst h)) (d.injective (congrArg Prod.snd h))
  · exact Prod.ext (a.injective (congrArg Prod.snd h)) (d.injective (congrArg Prod.fst h))

theorem old_joins (opposite : Bool) (a d : Order) (e : J) :
    Kind.K33.graph.Joins (oldId opposite a d e) (nodeMap opposite a d (.inl e.1))
      (nodeMap opposite a d (.inr e.2)) := by
  cases opposite
  · exact .inl rfl
  · exact .inr rfl

variable (X : Subdivision Kind.K33.graph G₀) (F : Finset E₀)
variable (opposite : Bool) (a d : Order)

abbrev image (i : U) : V₀ := X.branch (nodeMap opposite a d i)

structure TwoChords where
  e₀ : E₀
  e₁ : E₀
  active₀ : e₀∈F
  active₁ : e₁∈F
  joins₀ : G₀.Joins e₀ (image X opposite a d (.inl 0)) (image X opposite a d (.inl 1))
  joins₁ : G₀.Joins e₁ (image X opposite a d (.inl 1)) (image X opposite a d (.inl 2))

structure Exterior where
  path : G₀.Path (image X opposite a d (.inr 0)) (image X opposite a d (.inr 1))
  active : path.edges⊆F
  outside : ∀ x, path.Interior x → ¬ OnCore X x

def embed : U ↪ V₀ :=
  ⟨image X opposite a d,fun _ _ h => nodeMap_inj opposite a d (X.branch.injective h)⟩

private theorem image_ne {x y : U} (h : x≠y) : image X opposite a d x≠image X opposite a d y :=
  fun eq => h ((embed X opposite a d).injective eq)

private theorem image_on (x : U) : OnCore X (image X opposite a d x) := branch_on X _

private theorem true_A {i j : Fin 3} (h : i≠j) {e : E₀}
    (hJ : G₀.Joins e (image X opposite a d (.inl i)) (image X opposite a d (.inl j))) :
    TrueChord X e := by
  cases opposite
  · exact ⟨a i,a j,fun ha => h (a.injective ha),Or.inl hJ⟩
  · exact ⟨a i,a j,fun ha => h (a.injective ha),Or.inr hJ⟩

private theorem true_D {i j : Fin 3} (h : i≠j) {e : E₀}
    (hJ : G₀.Joins e (image X opposite a d (.inr i)) (image X opposite a d (.inr j))) :
    TrueChord X e := by
  cases opposite
  · exact ⟨d i,d j,fun ha => h (d.injective ha),Or.inr hJ⟩
  · exact ⟨d i,d j,fun ha => h (d.injective ha),Or.inl hJ⟩

private theorem short_edges {x y : V₀} {e : E₀} (hn : x≠y) (hJ : G₀.Joins e x y) :
    (Graph.onePath hn hJ).edges={e} := by
  ext f
  simp only [Graph.Path.mem_edges,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩
    rfl
  · rintro rfl
    exact ⟨(show Fin (Graph.onePath hn hJ).length from (0:Fin 1)),rfl⟩

private theorem short_empty {x y : V₀} {e : E₀} (hn : x≠y) (hJ : G₀.Joins e x y)
    (z : V₀) : ¬ (Graph.onePath hn hJ).Interior z := by
  rintro ⟨i,h₁,h₂,_⟩
  change Fin 2 at i
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with w|w
  · exact h₁ w
  · exact h₂ w

variable {X F opposite a d}
variable (C : TwoChords X F opposite a d) (Q : Exterior X F opposite a d)

theorem chord₀_not_old : C.e₀∉X.edges := trueChord_not_old X (true_A X opposite a d (by decide) C.joins₀)
theorem chord₁_not_old : C.e₁∉X.edges := trueChord_not_old X (true_A X opposite a d (by decide) C.joins₁)

private theorem path_on_core_pos {i : Fin (Q.path.length+1)}
    (hi : OnCore X (Q.path.vertex i)) : i=0 ∨ i=Fin.last Q.path.length := by
  rcases Q.path.ends_or_interior i with h|h|h
  · exact .inl h
  · exact .inr h
  · exact (Q.outside _ h hi).elim

theorem path_not_old : Disjoint Q.path.edges X.edges := Finset.disjoint_left.mpr (by
  intro e he ho
  obtain ⟨i,rfl⟩ := (Q.path.mem_edges e).mp he
  have ha := path_on_core_pos Q (incident_on_core X ho (Q.path.adjacent i).incident_left)
  have hb := path_on_core_pos Q (incident_on_core X ho (Q.path.adjacent i).incident_right)
  have hf : i.castSucc = 0 := ha.resolve_right (fun h => by
    have hh := congrArg Fin.val h
    change i.val=Q.path.length at hh
    exact (Nat.ne_of_lt i.isLt) hh)
  have hl : i.succ = Fin.last Q.path.length := hb.resolve_left (fun h => by
    have hh := congrArg Fin.val h
    change i.val+1=0 at hh
    omega)
  have hJ := Q.path.adjacent i
  rw [hf,hl,Q.path.first,Q.path.last] at hJ
  exact trueChord_not_old X (true_D X opposite a d (by decide) hJ) ho)

private theorem path_avoids_A (i : Fin 3) (p : Fin (Q.path.length+1)) :
    Q.path.vertex p≠image X opposite a d (.inl i) := by
  intro h
  have hh := path_on_core_pos Q (h.symm ▸ image_on X opposite a d (.inl i))
  rcases hh with hh|hh
  · rw [hh,Q.path.first] at h
    exact image_ne X opposite a d (by simp : (.inr (0 : Fin 3) : U) ≠ .inl i) h
  · rw [hh,Q.path.last] at h
    exact image_ne X opposite a d (by simp : (.inr (1 : Fin 3) : U) ≠ .inl i) h

theorem path_not_chord₀ : C.e₀∉Q.path.edges := by
  intro h
  obtain ⟨p,hp⟩ := Q.path.incident_vertex h C.joins₀.incident_left
  exact path_avoids_A Q 0 p hp

theorem path_not_chord₁ : C.e₁∉Q.path.edges := by
  intro h
  obtain ⟨p,hp⟩ := Q.path.incident_vertex h C.joins₁.incident_left
  exact path_avoids_A Q 1 p hp

theorem chords_distinct : C.e₀≠C.e₁ := by
  intro h
  have H := C.joins₀
  rw [h] at H
  rcases H with H|H <;> rcases C.joins₁ with H'|H'
  · exact image_ne X opposite a d (by decide : (.inl (0 : Fin 3) : U) ≠ .inl 1)
      (congrArg Prod.fst (H.symm.trans H'))
  · exact image_ne X opposite a d (by decide : (.inl (0 : Fin 3) : U) ≠ .inl 2)
      (congrArg Prod.fst (H.symm.trans H'))
  · exact image_ne X opposite a d (by decide : (.inl (0 : Fin 3) : U) ≠ .inl 2)
      (congrArg Prod.snd (H.symm.trans H'))
  · exact image_ne X opposite a d (by decide : (.inl (0 : Fin 3) : U) ≠ .inl 1)
      (congrArg Prod.snd (H.symm.trans H'))


def leg₀ : G₀.Path (image X opposite a d (.inl 0)) (image X opposite a d (.inl 1)) :=
  Graph.onePath (image_ne X opposite a d (by decide)) C.joins₀

def leg₁ : G₀.Path (image X opposite a d (.inl 1)) (image X opposite a d (.inl 2)) :=
  Graph.onePath (image_ne X opposite a d (by decide)) C.joins₁

theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 :=
  (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i

def auxiliaryWire (i : Fin 3) :
    G₀.Path (image X opposite a d (endsExtra i).1) (image X opposite a d (endsExtra i).2) :=
  if hi : i=0 then (leg₀ C).relabelEnds (by subst i; rfl) (by subst i; rfl)
  else if hj : i=1 then (leg₁ C).relabelEnds (by subst i; rfl) (by subst i; rfl)
  else Q.path.relabelEnds (by rw [((three_cases i).resolve_left hi).resolve_left hj];rfl)
      (by rw [((three_cases i).resolve_left hi).resolve_left hj];rfl)

def support₀ (i : Fin 3) : Finset E₀ :=
  if i=0 then {C.e₀} else if i=1 then {C.e₁} else Q.path.edges

theorem auxiliary_edges (i : Fin 3) : (auxiliaryWire C Q i).edges = support₀ C Q i := by
  rcases three_cases i with rfl|rfl|rfl
  · change (leg₀ C).edges={C.e₀}
    exact short_edges _ _
  · change (leg₁ C).edges={C.e₁}
    exact short_edges _ _
  · rfl

theorem auxiliary_interior (i : Fin 3) (z : V₀) :
    (auxiliaryWire C Q i).Interior z ↔ i=2 ∧ Q.path.Interior z := by
  rcases three_cases i with rfl|rfl|rfl
  · change (leg₀ C).Interior z ↔ (0 : Fin 3)=2 ∧ Q.path.Interior z
    exact ⟨fun h => (short_empty _ C.joins₀ z h).elim,fun h => (by decide : (0 : Fin 3)≠2) h.1 |>.elim⟩
  · change (leg₁ C).Interior z ↔ (1 : Fin 3)=2 ∧ Q.path.Interior z
    exact ⟨fun h => (short_empty _ C.joins₁ z h).elim,fun h => (by decide : (1 : Fin 3)≠2) h.1 |>.elim⟩
  · change Q.path.Interior z ↔ (2 : Fin 3)=2 ∧ Q.path.Interior z
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

theorem auxiliary_not_old (i : Fin 3) : Disjoint (support₀ C Q i) X.edges := by
  rcases three_cases i with rfl|rfl|rfl
  · simpa [support₀] using chord₀_not_old C
  · simpa [support₀, show (1 : Fin 3)≠0 by decide] using chord₁_not_old C
  · simpa [support₀,(show (2 : Fin 3)≠0 by decide),(show (2 : Fin 3)≠1 by decide)] using path_not_old Q

theorem auxiliary_subset (i : Fin 3) : support₀ C Q i ⊆ F := by
  rcases three_cases i with rfl|rfl|rfl
  · simpa [support₀] using C.active₀
  · simpa [support₀,show (1 : Fin 3)≠0 by decide] using C.active₁
  · simpa [support₀,(show (2 : Fin 3)≠0 by decide),(show (2 : Fin 3)≠1 by decide)] using Q.active

theorem auxiliary_disjoint (i j : Fin 3) (h : i≠j) : Disjoint (support₀ C Q i) (support₀ C Q j) := by
  have hn01 : (1 : Fin 3)≠0 := by decide
  have hn02 : (2 : Fin 3)≠0 := by decide
  have hn12 : (2 : Fin 3)≠1 := by decide
  rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl
  · exact (h rfl).elim
  · simpa [support₀,hn01] using chords_distinct C
  · simpa [support₀,hn02,hn12] using path_not_chord₀ C Q
  · simpa [support₀,hn01] using (chords_distinct C).symm
  · exact (h rfl).elim
  · simpa [support₀,hn01,hn02,hn12] using path_not_chord₁ C Q
  · simpa [support₀,hn02,hn12,disjoint_comm] using path_not_chord₀ C Q
  · simpa [support₀,hn01,hn02,hn12,disjoint_comm] using path_not_chord₁ C Q
  · exact (h rfl).elim

def patchWire (e : CEdge) :
    G₀.Path (image X opposite a d (compressed.ends e).1)
      (image X opposite a d (compressed.ends e).2) :=
  match e with
  | .inl j => X.oriented (old_joins opposite a d j)
  | .inr i => auxiliaryWire C Q i

theorem patch_old_edges (j : J) : (patchWire C Q (.inl j)).edges=(X.wire (oldId opposite a d j)).edges :=
  X.oriented_edges (old_joins opposite a d j)

theorem patch_old_interior (j : J) (z : V₀) :
    (patchWire C Q (.inl j)).Interior z ↔ (X.wire (oldId opposite a d j)).Interior z :=
  X.oriented_interior (old_joins opposite a d j) z

theorem patch_new_edges (i : Fin 3) : (patchWire C Q (.inr i)).edges=support₀ C Q i :=
  auxiliary_edges C Q i

theorem patch_new_interior (i : Fin 3) (z : V₀) :
    (patchWire C Q (.inr i)).Interior z ↔ i=2 ∧ Q.path.Interior z :=
  auxiliary_interior C Q i z

theorem patch_disjoint (e f : CEdge) (h : e≠f) :
    Disjoint (patchWire C Q e).edges (patchWire C Q f).edges := by
  rcases e with e|e <;> rcases f with f|f
  · simp only [patch_old_edges]
    exact X.edge_disjoint _ _ (fun g => h (congrArg Sum.inl (oldId_inj opposite a d g)))
  · simp only [patch_old_edges,patch_new_edges]
    exact (auxiliary_not_old C Q f).symm.mono_left (fun g hg => (X.mem_edges g).mpr ⟨_,hg⟩)
  · simp only [patch_old_edges,patch_new_edges]
    exact (auxiliary_not_old C Q e).mono_right (fun g hg => (X.mem_edges g).mpr ⟨_,hg⟩)
  · simp only [patch_new_edges]
    exact auxiliary_disjoint C Q e f (fun g => h (congrArg Sum.inr g))

def patch : Subdivision compressed G₀ where
  branch := embed X opposite a d
  wire := patchWire C Q
  interior_avoids_branch := by
    intro e z h
    rcases e with j|i
    · exact X.interior_avoids_branch _ _ ((patch_old_interior C Q j _).mp h)
    · exact Q.outside _ ((patch_new_interior C Q i _).mp h).2 (image_on X opposite a d z)
  internal_disjoint := by
    intro e f hef z he hf
    rcases e with e|e <;> rcases f with f|f
    · exact X.internal_disjoint _ _
        (fun g => hef (congrArg Sum.inl (oldId_inj opposite a d g))) z
        ((patch_old_interior C Q e z).mp he) ((patch_old_interior C Q f z).mp hf)
    · exact Q.outside _ ((patch_new_interior C Q f z).mp hf).2
        ⟨_,((patch_old_interior C Q e z).mp he).choose,((patch_old_interior C Q e z).mp he).choose_spec.2.2⟩
    · exact Q.outside _ ((patch_new_interior C Q e z).mp he).2
        ⟨_,((patch_old_interior C Q f z).mp hf).choose,((patch_old_interior C Q f z).mp hf).choose_spec.2.2⟩
    · exact hef (congrArg Sum.inr (((patch_new_interior C Q e z).mp he).1.trans
        ((patch_new_interior C Q f z).mp hf).1.symm))
  edge_disjoint := patch_disjoint C Q

def nativeWitness : Subdivision Kind.K5.graph G₀ :=
  (patch C Q).composeShort witness len_short

theorem native_branch_exact (i : Fin 5) : (nativeWitness C Q).branch i =
    image X opposite a d (branchAt i) := rfl

theorem native_support_exact (e : E₀) :
    e∈(nativeWitness C Q).edges ↔
      (∃ j : J, oldUsed j ∧ e∈(X.wire (oldId opposite a d j)).edges) ∨
      e=C.e₀ ∨ e=C.e₁ ∨ e∈Q.path.edges := by
  rw [nativeWitness,(patch C Q).composeShort_edge_exact witness len_short]
  constructor
  · rintro ⟨j,hj,h⟩
    have hu := (exact_support j).mp hj
    change e∈(patchWire C Q j).edges at h
    rcases j with j|i
    · exact .inl ⟨j,hu,patch_old_edges C Q j ▸ h⟩
    · rw [patch_new_edges] at h
      rcases three_cases i with rfl|rfl|rfl
      · exact .inr (.inl (by simpa [support₀] using h))
      · exact .inr (.inr (.inl (by simpa [support₀,show (1 : Fin 3)≠0 by decide] using h)))
      · exact .inr (.inr (.inr (by simpa [support₀,(show (2 : Fin 3)≠0 by decide),
          (show (2 : Fin 3)≠1 by decide)] using h)))
  · rintro (⟨j,hj,h⟩|rfl|rfl|hp)
    · exact ⟨.inl j,(exact_support (.inl j)).mpr hj,(patch_old_edges C Q j).symm ▸ h⟩
    · refine ⟨.inr 0,(exact_support (.inr 0)).mpr trivial,?_⟩
      change C.e₀∈(patchWire C Q (.inr 0)).edges
      simp [patch_new_edges,support₀]
    · refine ⟨.inr 1,(exact_support (.inr 1)).mpr trivial,?_⟩
      change C.e₁∈(patchWire C Q (.inr 1)).edges
      simp [patch_new_edges,support₀,show (1 : Fin 3)≠0 by decide]
    · refine ⟨.inr 2,(exact_support (.inr 2)).mpr trivial,?_⟩
      change e∈(patchWire C Q (.inr 2)).edges
      simpa [patch_new_edges,support₀,(show (2 : Fin 3)≠0 by decide),
        (show (2 : Fin 3)≠1 by decide)] using hp

theorem native_support_subset (hX : X.edges⊆F) : (nativeWitness C Q).edges⊆F := by
  intro e he
  rcases (native_support_exact C Q e).mp he with ⟨j,_,hj⟩|rfl|rfl|hQ
  · exact hX ((X.mem_edges e).mpr ⟨oldId opposite a d j,hj⟩)
  · exact C.active₀
  · exact C.active₁
  · exact Q.active hQ

def NoNativeK5 (G : Graph V₀ E₀) (F : Finset E₀) : Prop :=
  ¬∃ D : Subdivision Kind.K5.graph G, D.edges⊆F

include C in
theorem no_exterior (hX : X.edges⊆F) (h5 : NoNativeK5 G₀ F) : ¬Nonempty (Exterior X F opposite a d) :=
  fun ⟨Q⟩ => h5 ⟨nativeWitness C Q,native_support_subset C Q hX⟩


def otherNode (opposite : Bool) (i : Fin 3) : U :=
  if opposite then Sum.inl i else Sum.inr i

@[simp] theorem nodeMap_other (i : Fin 3) :
    nodeMap opposite a d (.inr i) = otherNode opposite (d i) := by
  cases opposite <;> rfl

theorem otherNode_inj (opposite : Bool) : Function.Injective (otherNode opposite) := by
  cases opposite <;> intro i j h
  · exact Sum.inr.inj h
  · exact Sum.inl.inj h

def rawPair (p q : Fin 3) (i : Fin 3) : Fin 3 :=
  if i==0 then p else if i==1 then q
  else if p != 0 && q != 0 then 0 else if p != 1 && q != 1 then 1 else 2

theorem rawPair_inj : ∀ (p q : Fin 3) (_h : p≠q) (i j : Fin 3),
    rawPair p q i = rawPair p q j → i=j := by decide

def pairOrder {p q : Fin 3} (h : p≠q) : Order :=
  ⟨rawPair p q,rawPair_inj p q h⟩

@[simp] theorem pairOrder_first {p q : Fin 3} (h : p≠q) : pairOrder h 0=p := rfl
@[simp] theorem pairOrder_last {p q : Fin 3} (h : p≠q) : pairOrder h 1=q := rfl

private theorem nodeMap_inl_irrel (o : Bool) (aa dd ee : Order) (i : Fin 3) :
    nodeMap o aa dd (.inl i) = nodeMap o aa ee (.inl i) := by cases o <;> rfl

def TwoChords.withOrder (d' : Order) : TwoChords X F opposite a d' where
  e₀ := C.e₀
  e₁ := C.e₁
  active₀ := C.active₀
  active₁ := C.active₁
  joins₀ := by
    change G₀.Joins C.e₀ (X.branch (nodeMap opposite a d' (.inl 0))) (X.branch (nodeMap opposite a d' (.inl 1)))
    rw [nodeMap_inl_irrel opposite a d' d 0,nodeMap_inl_irrel opposite a d' d 1]
    exact C.joins₀
  joins₁ := by
    change G₀.Joins C.e₁ (X.branch (nodeMap opposite a d' (.inl 1))) (X.branch (nodeMap opposite a d' (.inl 2)))
    rw [nodeMap_inl_irrel opposite a d' d 1,nodeMap_inl_irrel opposite a d' d 2]
    exact C.joins₁

/-- Arbitrary distinct complementary nodes, not just a fixed pair of
ports in a prescribed order of the three complementary nodes. -/
theorem arbitrary_ports_force_witness (hX : X.edges⊆F) {p q : Fin 3} (hpq : p≠q)
    (P : G₀.Path (X.branch (otherNode opposite p)) (X.branch (otherNode opposite q)))
    (hP : P.edges⊆F) (hV : ∀ x, P.Interior x → ¬ OnCore X x) :
    ∃ D : Subdivision Kind.K5.graph G₀, D.edges⊆F ∧
      P.edges⊆D.edges ∧ C.e₀∈D.edges ∧ C.e₁∈D.edges := by
  let ord := pairOrder hpq
  let C' := C.withOrder ord
  let Q : Exterior X F opposite a ord :=
    ⟨P.relabelEnds (by simp [ord]) (by simp [ord]),hP,hV⟩
  let D := nativeWitness C' Q
  refine ⟨D,native_support_subset C' Q hX,?_,?_,?_⟩
  · intro e he
    exact (native_support_exact C' Q e).mpr (.inr (.inr (.inr he)))
  · exact (native_support_exact C' Q C.e₀).mpr (.inr (.inl rfl))
  · exact (native_support_exact C' Q C.e₁).mpr (.inr (.inr (.inl rfl)))

include C in
theorem no_complementary_path (hX : X.edges⊆F) (h5 : NoNativeK5 G₀ F) {p q : Fin 3} (hpq : p≠q)
    (P : G₀.Path (X.branch (otherNode opposite p)) (X.branch (otherNode opposite q)))
    (hP : P.edges⊆F) (hV : ∀ x, P.Interior x → ¬ OnCore X x) : False := by
  obtain ⟨D,hD,_,_,_⟩ := arbitrary_ports_force_witness C hX hpq P hP hV
  exact h5 ⟨D,hD⟩

include C in
theorem no_opposite_chord (hX : X.edges⊆F) (h5 : NoNativeK5 G₀ F) {p q : Fin 3} (hpq : p≠q)
    {e : E₀} (he : e∈F)
    (hJ : G₀.Joins e (X.branch (otherNode opposite p)) (X.branch (otherNode opposite q))) : False := by
  have hn := fun h => hpq (otherNode_inj opposite (X.branch.injective h))
  exact no_complementary_path C hX h5 hpq (Graph.onePath hn hJ)
    (by rw [short_edges]; simpa using he) (fun z hz => (short_empty _ _ z hz).elim)






end
end Kuratowski.CoreBridges.ModeII

