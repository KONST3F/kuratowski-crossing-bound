import Kuratowski.NativeStarFaces
import Kuratowski.NativeFaceRim

/-! Native graph and rotation after deleting a pole. Real edge IDs are
lifted/restricted explicitly, not reidentified by coincident endpoints. -/
namespace Kuratowski.Rotation.PoleDeletion
open scoped Classical
open UnitRouting.Split
open FaceSimplicity
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (v : V)

abbrev OutsideVertex (v : V) := {x : V // x≠v}
abbrev OutsideEdge (G : Graph V E) (v : V) := {e : E // ¬G.Incident e v}

def graph : Graph (OutsideVertex v) (OutsideEdge G v) where
  ends e := (⟨(G.ends e.val).1,fun h => e.property (Or.inl h)⟩,
    ⟨(G.ends e.val).2,fun h => e.property (Or.inr h)⟩)

def oldDart (d : DType (OutsideEdge G v)) : DType E :=
  (⟨d.1.val.val,Finset.mem_univ _⟩,d.2)

omit [Fintype V] in
theorem oldDart_injective : Function.Injective (oldDart (G:=G) v) := by
  intro d e h
  exact Prod.ext (Subtype.ext (Subtype.ext (congrArg (fun x : DType E => x.1.val) h)))
    (congrArg (fun x : DType E => x.2) h)

def active (d : DType E) : Prop := ¬G.Incident d.1.val v

def newDart (d : DType E) (h : active (G:=G) v d) : DType (OutsideEdge G v) :=
  (⟨⟨d.1.val,h⟩,Finset.mem_univ _⟩,d.2)

omit [Fintype V] in
theorem newDart_old (d : DType (OutsideEdge G v)) :
    newDart v (oldDart v d) d.1.val.property=d := rfl

omit [Fintype V] in
theorem oldDart_new (d : DType E) (h : active (G:=G) v d) :
    oldDart v (newDart v d h)=d := rfl

def project (d : DType E) : Option (DType (OutsideEdge G v)) :=
  if h : active (G:=G) v d then some (newDart v d h) else none

omit [Fintype V] in
theorem project_spec {d : DType E} (y : DType (OutsideEdge G v)) :
    project (G:=G) v d=some y ↔ oldDart v y=d := by
  unfold project
  by_cases h : active (G:=G) v d
  · rw [dite_eq_left h,Option.some_inj]
    constructor
    · intro he
      rw [← he]
      exact oldDart_new v d h
    · intro he
      exact oldDart_injective v ((oldDart_new v d h).trans he.symm)
  · rw [dite_eq_right h]
    constructor
    · intro h'
      contradiction
    · intro he
      exact (h (he ▸ y.1.val.property)).elim

omit [Fintype V] in
theorem oldDart_flip (d : DType (OutsideEdge G v)) :
    oldDart v (flip d)=flip (oldDart v d) := rfl

omit [Fintype V] in
theorem oldDart_owner (d : DType (OutsideEdge G v)) :
    dartVertex G (oldDart v d)=(dartVertex (graph (G:=G) v) d).val := by
  obtain ⟨e,b⟩ := d
  cases b <;> rfl

omit [Fintype V] [Fintype E] in
theorem graph_simple (hG : G.IsSimple) : (graph (G:=G) v).IsSimple := by
  constructor
  · intro e he
    exact hG.1 e.val (congrArg Subtype.val he)
  · intro a b hab
    apply Subtype.ext
    apply hG.2
    exact hab.elim (fun h => Or.inl (congrArg (Prod.map Subtype.val Subtype.val) h))
      (fun h => Or.inr (congrArg (Prod.map Subtype.val Subtype.val) h))

private def mapVertex {a b : V} (P : G.Path a b)
    (h : ∀ i,P.vertex i≠v) (i : Fin (P.length+1)) : OutsideVertex v := ⟨P.vertex i,h i⟩

omit [Fintype V] [Fintype E] in
private theorem mapEdge_active {a b : V} (P : G.Path a b)
    (h : ∀ i,P.vertex i≠v) (i : Fin P.length) : ¬G.Incident (P.edge i) v := by
  intro hi
  exact (P.incident_at hi).elim (h i.castSucc) (h i.succ)

def path {a b : OutsideVertex v} (P : G.Path a.val b.val) (h : ∀ i,P.vertex i≠v) :
    (graph (G:=G) v).Path a b where
  length := P.length
  positive := P.positive
  vertex := ⟨mapVertex v P h,fun _ _ he => P.vertex.injective (congrArg Subtype.val he)⟩
  edge := ⟨fun i => ⟨P.edge i,mapEdge_active v P h i⟩,
    fun _ _ he => P.edge.injective (congrArg Subtype.val he)⟩
  first := Subtype.ext P.first
  last := Subtype.ext P.last
  adjacent := fun i =>
    (P.adjacent i).elim (fun h => Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))) (fun h => Or.inr
      (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))

omit [Fintype V] [Fintype E] in
/-- Original connectivity after two original vertices are deleted implies
there is no cut vertex after deleting this pole. -/
theorem no_cut (hC : UnitRouting.Stage.DeletionThree G) :
    NoCutVertex (graph (G:=G) v) := by
  intro z a b ha hb
  let X : Finset V := {v,z.val}
  have hX : X.card<3 := by
    exact Nat.lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)
  have ha' : a.val∉X := by
    simp only [X,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨a.property,fun h => ha (Subtype.ext h)⟩
  have hb' : b.val∉X := by
    simp only [X,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨b.property,fun h => hb (Subtype.ext h)⟩
  rcases hC X hX a.val b.val ha' hb' with ⟨h,_⟩|⟨P,hP⟩
  · exact Or.inl ⟨Subtype.ext h,by simpa only [Finset.mem_singleton]⟩
  · have hh (i : Fin (P.length+1)) : P.vertex i≠v := fun h => hP i (by simp [X,h])
    exact Or.inr ⟨path v P hh,fun i h => hP i (by
      have h' := congrArg Subtype.val (Finset.mem_singleton.mp h)
      change P.vertex i=z.val at h'
      simp [X,h'])⟩

variable (D : DartRotation G (allEdges (E:=E)))

def restrictWord (x : OutsideVertex v) : List (DType (OutsideEdge G v)) :=
  (D.word x.val).filterMap (project (G:=G) v)

omit [Fintype V] in
theorem restrictWord_mem (x : OutsideVertex v) (d : DType (OutsideEdge G v)) :
    d∈restrictWord v D x ↔ dartVertex (graph (G:=G) v) d=x := by
  rw [restrictWord,List.mem_filterMap]
  constructor
  · rintro ⟨q,hq,he⟩
    rw [project_spec v d] at he
    subst q
    exact Subtype.ext ((oldDart_owner v d).symm.trans ((D.contents _ _).mp hq))
  · intro h
    refine ⟨oldDart v d,?_,(project_spec v d).mpr rfl⟩
    exact (D.contents _ _).mpr ((oldDart_owner v d).trans (congrArg Subtype.val h))

omit [Fintype V] in
theorem project_filter_map (L : List (DType E)) :
    ((L.filterMap (project (G:=G) v)).map (oldDart v)) =
      L.filter (fun x => decide (active (G:=G) v x)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : active (G:=G) v a <;> simp [project,h,ih,oldDart_new]

omit [Fintype V] in
theorem restrictWord_nodup (x : OutsideVertex v) : (restrictWord v D x).Nodup := by
  apply nodup_of_map_nodup (oldDart v)
  rw [restrictWord,project_filter_map]
  exact List.filter_sublist.nodup (D.nodup x.val)

theorem restrictWord_nonempty (hC : UnitRouting.Stage.DeletionThree G)
    (hV : 3≤Fintype.card V) (x : OutsideVertex v) : restrictWord v D x≠[] := by
  let X : Finset V := {v,x.val}
  have hsmall : X.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  have hex : ∃ y : V,y∉X := by
    by_contra h
    have hcont : (Finset.univ : Finset V)⊆X := fun w _ => by by_contra h'; exact h ⟨w,h'⟩
    have hCd := Finset.card_le_card hcont
    rw [Finset.card_univ] at hCd
    omega
  obtain ⟨y,hy⟩ := hex
  have hyv : y≠v := fun h => hy (by simp [X,h])
  have hyx : x.val≠y := fun h => hy (by simp [X,h])
  have hCv : ({v}:Finset V).card<3 := by simp
  have hxv : x.val∉({v}:Finset V) := by simpa using x.property
  have hyv' : y∉({v}:Finset V) := by simpa using hyv
  rcases hC {v} hCv x.val y hxv hyv' with ⟨h,_⟩|⟨P,hP⟩
  · exact (hyx h).elim
  · have hGood i : P.vertex i≠v := fun h => hP i (by simp [h])
    let P' := path v (a:=x) (b:=⟨y,hyv⟩) P hGood
    let i : Fin P'.length := ⟨0,P'.positive⟩
    have hA := P'.adjacent i
    have hi : i.castSucc=0 := Fin.ext rfl
    rw [hi,P'.first] at hA
    have hex : ∃ b, dartVertex (graph (G:=G) v) ((⟨P'.edge i,Finset.mem_univ _⟩ : allEdges (E:=OutsideEdge G v)),b)=x := by
      rcases hA with h|h
      · exact ⟨false,congrArg Prod.fst h⟩
      · exact ⟨true,congrArg Prod.snd h⟩
    obtain ⟨b,hb⟩ := hex
    have hm := (restrictWord_mem v D x _).mpr hb
    intro hn
    rw [hn] at hm
    exact List.not_mem_nil hm

def rotation (hC : UnitRouting.Stage.DeletionThree G) (hV : 3≤Fintype.card V) :
    DartRotation (graph (G:=G) v) (allEdges (E:=OutsideEdge G v)) where
  word := restrictWord v D
  nodup := restrictWord_nodup v D
  nonempty := restrictWord_nonempty v D hC hV
  contents := restrictWord_mem v D

#print axioms no_cut
#print axioms rotation

end
end Kuratowski.Rotation.PoleDeletion

