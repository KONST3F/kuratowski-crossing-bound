import Kuratowski.ContractionPath

namespace Kuratowski.SimpleContraction
open scoped Classical
universe u v
noncomputable section
variable {V : Type u} {E : Type v} [LinearOrder V]
variable (G : Graph V E) {u v : V} (hne : u≠v)

abbrev Vertex (v : V) := {a : V // a≠v}
def pole : Vertex v := ⟨u,hne⟩
def collapse (x : V) : Vertex v := if h : x=v then pole hne else ⟨x,h⟩

@[simp] theorem collapse_left : collapse hne u=pole hne := by simp [collapse,hne,pole]
@[simp] theorem collapse_right : collapse hne v=pole hne := by simp [collapse]

theorem collapse_nonright {x : V} (h : x≠v) : (collapse hne x).val=x := by simp [collapse,h]

theorem collapse_survivor (x : Vertex v) : collapse hne x.val=x := Subtype.ext (collapse_nonright hne x.2)

theorem collapse_eq_at (x : V) : collapse hne x=pole hne ↔ x=u ∨ x=v := by
  by_cases hx : x=v
  · simp [hx]
  · have hh := collapse_nonright hne hx
    constructor
    · intro h
      exact Or.inl (hh.symm.trans (congrArg Subtype.val h))
    · rintro (rfl|h)
      · exact collapse_left hne
      · exact (hx h).elim

theorem collapse_fst (e : E) (x y : V) (h : G.Joins e x y) :
    (Prod.map (collapse hne) (collapse hne) (G.ends e))=(collapse hne x,collapse hne y) ∨
      (Prod.map (collapse hne) (collapse hne) (G.ends e))=(collapse hne y,collapse hne x) :=
  h.elim (fun h => Or.inl (congrArg (Prod.map (collapse hne) (collapse hne)) h))
    (fun h => Or.inr (congrArg (Prod.map (collapse hne) (collapse hne)) h))

def MappedJoins (e : E) (a b : Vertex v) : Prop :=
  Prod.map (collapse hne) (collapse hne) (G.ends e)=(a,b) ∨
  Prod.map (collapse hne) (collapse hne) (G.ends e)=(b,a)

def Edge := {p : Vertex v × Vertex v // p.1<p.2 ∧ ∃ e : E,MappedJoins G hne e p.1 p.2}

def graph : Graph (Vertex v) (Edge G hne) := ⟨Subtype.val⟩

def rep (j : Edge G hne) : E := Classical.choose j.2.2
theorem rep_spec (j : Edge G hne) : MappedJoins G hne (rep G hne j) j.1.1 j.1.2 :=
  Classical.choose_spec j.2.2

private theorem eq_pairs_of_mapped {e : E} {a b c d : Vertex v}
    (h : MappedJoins G hne e a b) (h' : MappedJoins G hne e c d) :
    (a,b)=(c,d) ∨ (a,b)=(d,c) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.symm.trans h')
  · exact Or.inr (h.symm.trans h')
  · exact Or.inr (congrArg Prod.swap (h.symm.trans h'))
  · exact Or.inl (congrArg Prod.swap (h.symm.trans h'))

theorem isSimple : (graph G hne).IsSimple := by
  constructor
  · intro j h
    exact (ne_of_lt j.2.1) h
  · intro j l h
    rcases h with h|h
    · exact Subtype.ext h
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change j.1.1=l.1.2 at h₁
      change j.1.2=l.1.1 at h₂
      have hh := j.2.1
      rw [h₁,h₂] at hh
      exact (lt_asymm hh l.2.1).elim

def repEmbedding : Edge G hne ↪ E where
  toFun := rep G hne
  inj' a b h := by
    have hh := eq_pairs_of_mapped G hne (rep_spec G hne a) (h.symm ▸ rep_spec G hne b)
    rcases hh with hh|hh
    · exact Subtype.ext hh
    · have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg Prod.snd hh
      have ha := a.2.1
      rw [h₁,h₂] at ha
      exact (lt_asymm ha b.2.1).elim

theorem has_join {e : E} {x y : V} (h : G.Joins e x y) (hd : collapse hne x≠collapse hne y) :
    ∃ j : Edge G hne,(graph G hne).Joins j (collapse hne x) (collapse hne y) := by
  have hh : MappedJoins G hne e (collapse hne x) (collapse hne y) := collapse_fst G hne e x y h
  rcases lt_or_gt_of_ne hd with ha|ha
  · exact ⟨⟨_,ha,e,hh⟩,Or.inl rfl⟩
  · exact ⟨⟨(collapse hne y,collapse hne x),ha,e,hh.symm⟩,Or.inr rfl⟩

theorem has_ordinary_join {e : E} {a b : Vertex v} (h : G.Joins e a.val b.val)
    (hab : a≠b) : ∃ j : Edge G hne,(graph G hne).Joins j a b := by
  have hh : collapse hne a.val≠collapse hne b.val := by simpa only [collapse_survivor] using hab
  simpa only [collapse_survivor] using has_join G hne h hh

private theorem rep_mapped {j : Edge G hne} {a b : Vertex v}
    (h : (graph G hne).Joins j a b) : MappedJoins G hne (rep G hne j) a b := by
  have hh := rep_spec G hne j
  rcases h with h|h
  · rw [show j.val=(a,b) from h] at hh
    exact hh
  · rw [show j.val=(b,a) from h] at hh
    exact hh.symm

def lift (j : Edge G hne) (a : Vertex v) : V :=
  if a=pole hne then (if G.Incident (rep G hne j) v then v else u) else a.val

theorem lift_back (j : Edge G hne) (a : Vertex v) : collapse hne (lift G hne j a)=a := by
  unfold lift
  split
  · rename_i h
    split
    · exact (collapse_right hne).trans h.symm
    · exact (collapse_left hne).trans h.symm
  · exact collapse_survivor hne a

theorem lift_at (j : Edge G hne) : lift G hne j (pole hne)=u ∨ lift G hne j (pole hne)=v := by
  rw [lift,ite_eq_left rfl]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem lift_actual_end {j : Edge G hne} {a b : Vertex v} {x y : V}
    (ha : collapse hne x=a) (hb : collapse hne y=b) (hne' : a≠b)
    (h : G.Joins (rep G hne j) x y) : lift G hne j a=x := by
  unfold lift
  split
  · rename_i hA
    have hy : y≠v := by
      intro hy
      have hh : collapse hne y=pole hne := by rw [hy,collapse_right]
      exact hne' (hA.trans (hh.symm.trans hb))
    rcases (collapse_eq_at hne x).mp (ha.trans hA) with hx|hx
    · have hnot : ¬G.Incident (rep G hne j) v := by
        intro hh
        rcases h with h|h <;> rw [Graph.Incident,h] at hh
        · exact hh.elim (fun e => hne (hx.symm.trans e)) hy
        · exact hh.elim hy (fun e => hne (hx.symm.trans e))
      rw [ite_eq_right hnot]
      exact hx.symm
    · rw [ite_eq_left (hx ▸ h.incident_left)]
      exact hx.symm
  · rename_i hA
    have hx : x≠v := by
      intro hx
      exact hA (ha.symm.trans (by rw [hx,collapse_right]))
    exact (congrArg Subtype.val ha).symm.trans (collapse_nonright hne hx)

theorem lift_joins {j : Edge G hne} {a b : Vertex v} (h : (graph G hne).Joins j a b) :
    G.Joins (rep G hne j) (lift G hne j a) (lift G hne j b) := by
  have hab : a≠b := by
    intro he
    subst b
    rcases h with h|h
    · exact (isSimple G hne).1 j ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    · exact (isSimple G hne).1 j ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  rcases rep_mapped G hne h with hh|hh
  · have hJ : G.Joins (rep G hne j) (G.ends (rep G hne j)).1 (G.ends (rep G hne j)).2 := Or.inl rfl
    have ha := lift_actual_end G hne (congrArg Prod.fst hh) (congrArg Prod.snd hh) hab hJ
    have hb := lift_actual_end G hne (congrArg Prod.snd hh) (congrArg Prod.fst hh) hab.symm hJ.symm
    rwa [ha,hb]
  · have hJ : G.Joins (rep G hne j) (G.ends (rep G hne j)).1 (G.ends (rep G hne j)).2 := Or.inl rfl
    have ha := lift_actual_end G hne (congrArg Prod.snd hh) (congrArg Prod.fst hh) hab hJ.symm
    have hb := lift_actual_end G hne (congrArg Prod.fst hh) (congrArg Prod.snd hh) hab.symm hJ
    rw [ha,hb]
    exact hJ.symm

def splitRep {e : E} (he : G.Joins e u v) : SplitRep G (graph G hne) (pole hne) where
  back := collapse hne
  ordinary := Subtype.val
  repr := repEmbedding G hne
  left := u
  right := v
  distinct := hne
  back_left := collapse_left hne
  back_right := collapse_right hne
  bridge := e
  bridge_joins := he
  bridge_unused j h := by
    change rep G hne j=e at h
    have hj := rep_spec G hne j
    rw [h,MappedJoins] at hj
    have hh := collapse_fst G hne e u v he
    rw [collapse_left,collapse_right] at hh
    have hh := hh.elim id id
    rw [hh] at hj
    rcases hj with hj|hj
    · exact (ne_of_lt j.2.1) ((congrArg Prod.fst hj).symm.trans (congrArg Prod.snd hj))
    · exact (ne_of_lt j.2.1) ((congrArg Prod.snd hj).symm.trans (congrArg Prod.fst hj))
  lift := lift G hne
  lift_back := lift_back G hne
  ordinary_back := collapse_survivor hne
  lift_ordinary j a h := by rw [lift,ite_eq_right h]
  lift_w := lift_at G hne
  joins h := lift_joins G hne h

#print axioms has_ordinary_join
#print axioms isSimple
#print axioms splitRep
end
end Kuratowski.SimpleContraction
