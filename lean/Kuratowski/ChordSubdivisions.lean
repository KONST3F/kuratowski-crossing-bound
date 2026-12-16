import Kuratowski.TripodVirtualChord

namespace Kuratowski.Graph.Path
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : Graph V E}

theorem one_visits {s t : V} (P : G.Path s t) (h : P.length=1) {x : V} (hx : P.Visits x) :
    x=s ∨ x=t := by
  rcases P.visits_cases hx with hh|hh|⟨j,hj₀,hj₁,_⟩
  · exact Or.inl hh
  · exact Or.inr hh
  · have hj := j.isLt
    have hh₀ : j.val≠0 := fun h => hj₀ (Fin.ext h)
    have hh₁ : j.val≠P.length := fun h => hj₁ (Fin.ext h)
    omega

theorem one_no_interior {s t : V} (P : G.Path s t) (h : P.length=1) {x : V} :
    ¬ P.Interior x := by
  intro hx
  rcases P.one_visits h (P.visits_of_interior hx) with he|he
  · exact P.interior_ne_start hx he
  · exact P.interior_ne_end hx he

theorem two_edge_cable {a b c : V} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (e f : E) (he : G.Joins e a c) (hf : G.Joins f c b) :
    ∃ Q : G.Path a b,Q.edges={e,f} ∧ ∀ x,Q.Interior x ↔ x=c := by
  let L := G.directPath e he hac
  let R := G.directPath f hf hbc.symm
  have hL : L.length=1 := G.directPath_one e he hac
  have hR : R.length=1 := G.directPath_one f hf hbc.symm
  have hJoin (x : V) (hl : L.Visits x) (hr : R.Visits x) : x=c := by
    rcases L.one_visits hL hl with h|h
    · rcases R.one_visits hR hr with h'|h'
      · exact h'
      · exact (hab (h.symm.trans h')).elim
    · exact h
  let jn := onlyJoin_of_common L R hJoin
  let dis := disjoint_edges_of_common L R c hJoin
  let Q := L.appendDisjoint R jn dis
  refine ⟨Q,?_,?_⟩
  · unfold Q
    rw [appendDisjoint_edges,G.directPath_edges,G.directPath_edges,Finset.singleton_union]
  · intro x
    unfold Q
    rw [appendDisjoint_interior]
    simp [L.one_no_interior hL,R.one_no_interior hR]

end
end Kuratowski.Graph.Path

namespace Kuratowski.Subdivision
open scoped Classical
noncomputable section
universe u v u' v' w
variable {U : Type u'} {L : Type v'} {V : Type u} {E : Type v}
variable {H : Graph U L} {G : Graph V E} (S : Subdivision H G)

private def replacementWire (j : L)
    (R : G.Path (S.branch (H.ends j).1) (S.branch (H.ends j).2)) (i : L) :
    G.Path (S.branch (H.ends i).1) (S.branch (H.ends i).2) :=
  if h : i=j then h.symm ▸ R else S.wire i

def replaceWire (j : L) (R : G.Path (S.branch (H.ends j).1) (S.branch (H.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i,i≠j → ∀ x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,i≠j → Disjoint R.edges (S.wire i).edges) : Subdivision H G where
  branch := S.branch
  wire := replacementWire S j R
  interior_avoids_branch i a := by
    by_cases h : i=j
    · subst i; simpa [replacementWire] using hAvoid a
    · simpa [replacementWire,h] using S.interior_avoids_branch i a
  internal_disjoint i k h x hx := by
    by_cases hi : i=j
    · subst i
      simpa [replacementWire,Ne.symm h] using hInt k h.symm x (by simpa [replacementWire] using hx)
    · by_cases hk : k=j
      · subst k
        simpa [replacementWire] using fun hy =>
          hInt i hi x hy (by simpa [replacementWire,hi] using hx)
      · simpa [replacementWire,hk] using S.internal_disjoint i k h x
          (by simpa [replacementWire,hi] using hx)
  edge_disjoint i k h := by
    by_cases hi : i=j
    · subst i
      simpa [replacementWire,Ne.symm h] using hDis k h.symm
    · by_cases hk : k=j
      · subst k
        simpa [replacementWire,hi] using (hDis i hi).symm
      · simpa [replacementWire,hi,hk] using S.edge_disjoint i k h

@[simp] theorem replaceWire_here (j : L) (R : G.Path (S.branch (H.ends j).1) (S.branch (H.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i,i≠j → ∀ x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,i≠j → Disjoint R.edges (S.wire i).edges) :
    (S.replaceWire j R hAvoid hInt hDis).wire j=R := by simp [replaceWire,replacementWire]

theorem replaceWire_there (j i : L) (h : i≠j)
    (R : G.Path (S.branch (H.ends j).1) (S.branch (H.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i,i≠j → ∀ x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,i≠j → Disjoint R.edges (S.wire i).edges) :
    (S.replaceWire j R hAvoid hInt hDis).wire i=S.wire i := by simp [replaceWire,replacementWire,h]

variable {L' : Type w} {H' : Graph U L'}

private def insertWireFn (inc : L ↪ L') (j : L') (_hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i)
    (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2)) (i : L') :
    G.Path (S.branch (H'.ends i).1) (S.branch (H'.ends i).2) :=
  if h : i=j then h.symm ▸ R else
    let l := Classical.choose (hpre i h)
    let e := (congrArg H'.ends (Classical.choose_spec (hpre i h))).symm.trans (hOld l)
    (S.wire l).adjust (congrArg (fun x : U×U => S.branch x.1) e.symm)
      (congrArg (fun x : U×U => S.branch x.2) e.symm)

private theorem insert_here_support (inc : L ↪ L') (j : L') (hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i)
    (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2)) :
    S.insertWireFn inc j hinj hpre hOld R j=R := by simp [insertWireFn]

private theorem insert_old_support (inc : L ↪ L') (j : L') (hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i)
    (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2)) (i : L) :
    (S.insertWireFn inc j hinj hpre hOld R (inc i)).edges=(S.wire i).edges ∧
    ∀ x,(S.insertWireFn inc j hinj hpre hOld R (inc i)).Interior x ↔ (S.wire i).Interior x := by
  have he (h : inc i≠j) : Classical.choose (hpre (inc i) h)=i :=
    inc.injective (Classical.choose_spec (hpre (inc i) h))
  simp only [insertWireFn,dite_eq_right (hinj i),Graph.Path.adjust_edges,Graph.Path.adjust_interior]
  let q := Classical.choose (hpre (inc i) (hinj i))
  change (S.wire q).edges=(S.wire i).edges ∧ ∀ x,(S.wire q).Interior x ↔ (S.wire i).Interior x
  have hq : q=i := he (hinj i)
  rw [hq]
  exact ⟨rfl,fun _ => Iff.rfl⟩

def insertWire (inc : L ↪ L') (j : L') (hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i)
    (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,Disjoint R.edges (S.wire i).edges) : Subdivision H' G where
  branch := S.branch
  wire := insertWireFn S inc j hinj hpre hOld R
  interior_avoids_branch i a := by
    by_cases h : i=j
    · subst i; rw [S.insert_here_support]; exact hAvoid a
    · obtain ⟨l,rfl⟩ := hpre i h
      rw [(S.insert_old_support inc j hinj hpre hOld R l).2]
      exact S.interior_avoids_branch l a
  internal_disjoint i k h x hx := by
    by_cases hi : i=j
    · subst i
      obtain ⟨l,rfl⟩ := hpre k h.symm
      rw [S.insert_here_support] at hx
      rw [(S.insert_old_support inc j hinj hpre hOld R l).2]
      exact hInt l x hx
    · obtain ⟨l,rfl⟩ := hpre i hi
      have hh := (S.insert_old_support inc j hinj hpre hOld R l).2 x |>.mp hx
      by_cases hk : k=j
      · subst k
        rw [S.insert_here_support]
        exact fun h => hInt l x h hh
      · obtain ⟨k',rfl⟩ := hpre k hk
        rw [(S.insert_old_support inc j hinj hpre hOld R k').2]
        exact S.internal_disjoint l k' (fun he => h (congrArg inc he)) x hh
  edge_disjoint i k h := by
    by_cases hi : i=j
    · subst i
      obtain ⟨l,rfl⟩ := hpre k h.symm
      rw [S.insert_here_support,(S.insert_old_support inc j hinj hpre hOld R l).1]
      exact hDis l
    · obtain ⟨l,rfl⟩ := hpre i hi
      rw [(S.insert_old_support inc j hinj hpre hOld R l).1]
      by_cases hk : k=j
      · subst k
        rw [S.insert_here_support]
        exact (hDis l).symm
      · obtain ⟨k',rfl⟩ := hpre k hk
        rw [(S.insert_old_support inc j hinj hpre hOld R k').1]
        exact S.edge_disjoint l k' (fun he => h (congrArg inc he))

@[simp] theorem insertWire_here (inc : L ↪ L') (j : L') (hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i) (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,Disjoint R.edges (S.wire i).edges) :
    (S.insertWire inc j hinj hpre hOld R hAvoid hInt hDis).wire j=R :=
  S.insert_here_support inc j hinj hpre hOld R

theorem insertWire_there_edges (inc : L ↪ L') (j : L') (hinj : ∀ l,inc l≠j)
    (hpre : ∀ i : L',i≠j → ∃ l,inc l=i) (hOld : ∀ l,H'.ends (inc l)=H.ends l)
    (R : G.Path (S.branch (H'.ends j).1) (S.branch (H'.ends j).2))
    (hAvoid : ∀ a : U, ¬ R.Interior (S.branch a))
    (hInt : ∀ i x,R.Interior x → ¬ (S.wire i).Interior x)
    (hDis : ∀ i,Disjoint R.edges (S.wire i).edges) (i : L) :
    ((S.insertWire inc j hinj hpre hOld R hAvoid hInt hDis).wire (inc i)).edges=(S.wire i).edges :=
  (S.insert_old_support inc j hinj hpre hOld R i).1

end
end Kuratowski.Subdivision

#print axioms Kuratowski.Graph.Path.two_edge_cable
#print axioms Kuratowski.Subdivision.replaceWire
#print axioms Kuratowski.Subdivision.insertWire

