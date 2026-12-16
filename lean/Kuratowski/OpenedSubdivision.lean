import Kuratowski.CellInverse

/-! Recover labelled edge words automatically from genuine graph paths
in the opened planarization. All route tests become typed subdivision
properties; the original and auxiliary (e.g. bend) label sets may differ. -/
namespace Kuratowski.PL.FragmentRecovery.Pieces
open Classical
noncomputable section

variable {L A : Type*} {m : ℕ} (P : Pieces L A m)

def opened : Graph L A := ⟨fun a => (P.begin a,P.finish a)⟩

def tags : List (Atom (A:=A))→List L
  | [] => []
  | p::xs => P.start p::((p::xs).map P.stop)

theorem stop_mem_tags {xs : List (Atom (A:=A))} {a : Atom (A:=A)} (ha : a∈xs) :
    P.stop a ∈ P.tags xs := by
  cases xs with
  | nil => cases ha
  | cons p xs =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem start_mem_tags {xs : List (Atom (A:=A))}
    (hh : xs.IsChain (fun a b => P.stop a=P.start b)) {a : Atom (A:=A)} (ha : a∈xs) :
    P.start a ∈ P.tags xs := by
  induction xs with
  | nil => cases ha
  | cons p r ih =>
    rcases List.mem_cons.mp ha with (rfl|ha)
    · exact List.mem_cons_self
    · cases r with
      | nil => cases ha
      | cons q r =>
        have H := List.isChain_cons.mp hh
        obtain (h|h) := List.mem_cons.mp (ih H.2 ha)
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl
            (h.trans (H.1 q (by simp)).symm)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem word_of_chain {xs : List (Atom (A:=A))} (hne : xs≠[])
    (hh : xs.IsChain (fun a b => P.stop a=P.start b)) (hn : (P.tags xs).Nodup)
    (he : (xs.map Prod.fst).Nodup) : P.Word xs := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons p r ih =>
    cases r with
    | nil => exact Word.one p
    | cons q r =>
      have HH := List.isChain_cons.mp hh
      have hJoin := HH.1 q (by simp)
      have hTags : P.tags (p::q::r)=P.start p::P.tags (q::r) := by
        change P.start p::P.stop p::(q::r).map P.stop =
          P.start p::P.start q::(q::r).map P.stop
        rw [hJoin]
      rw [hTags] at hn
      obtain ⟨hStart,hTail⟩ := List.nodup_cons.mp hn
      obtain ⟨hMap,hMapTail⟩ := List.nodup_cons.mp he
      have hQ : P.start q ∉ (q::r).map P.stop := (List.nodup_cons.mp hTail).1
      apply Word.cons p q (ih (by simp) HH.2 hTail hMapTail) hJoin
      · intro h
        exact hStart (h.symm ▸ List.mem_cons_self)
      · intro h
        exact hStart (h.symm ▸ P.stop_mem_tags (by simp : q∈q::r))
      · intro h
        exact hQ (List.mem_map.mpr ⟨q,List.mem_cons_self,h.symm.trans hJoin⟩)
      · intro a ha h
        exact hMap (List.mem_map.mpr ⟨a,ha,h.symm⟩)
      · intro a ha
        have hStartA := P.start_mem_tags HH.2 (List.mem_cons_of_mem q ha)
        have hStopA := P.stop_mem_tags (List.mem_cons_of_mem q ha)
        have H1 : P.start p≠P.start a := fun h => hStart (h.symm ▸ hStartA)
        have H2 : P.start p≠P.stop a := fun h => hStart (h.symm ▸ hStopA)
        have H4 : P.stop p≠P.stop a := by
          intro h
          exact hQ (List.mem_map.mpr ⟨a,List.mem_cons_of_mem q ha,h.symm.trans hJoin⟩)
        have H3 : P.stop p≠P.start a := by
          intro h
          cases r with
          | nil => cases ha
          | cons b r =>
            have HR := List.isChain_cons.mp HH.2
            have hRJoin := HR.1 b (by simp)
            have hTagR : P.tags (q::b::r)=P.start q::P.tags (b::r) := by
              change P.start q::P.stop q::(b::r).map P.stop =
                P.start q::P.start b::(b::r).map P.stop
              rw [hRJoin]
            rw [hTagR] at hTail
            have hv := P.start_mem_tags HR.2 ha
            exact (List.nodup_cons.mp hTail).1 ((h.symm.trans hJoin) ▸ hv)
        exact ⟨H1,H2,H3,H4⟩


theorem junctionLabels_dropLast (xs : List (Atom (A:=A))) :
    P.junctionLabels xs = xs.dropLast.map P.stop := by
  induction xs with
  | nil => rfl
  | cons p r ih =>
    cases r with
    | nil => rfl
    | cons q r =>
      change P.stop p::P.junctionLabels (q::r) = P.stop p::(q::r).dropLast.map P.stop
      rw [ih]

namespace OpenPath
variable {s t : L} (Q : (P.opened).Path s t)

def elem (i : Fin Q.length) : Atom (A:=A) :=
  (Q.edge i, if P.begin (Q.edge i)=Q.vertex i.castSucc ∧ P.finish (Q.edge i)=Q.vertex i.succ
            then false else true)

@[simp] theorem elem_edge (i : Fin Q.length) : (elem P Q i).1=Q.edge i := rfl

theorem elem_start (i : Fin Q.length) : P.start (elem P Q i)=Q.vertex i.castSucc := by
  obtain (h|h) := Q.adjacent i
  · have H := Prod.mk.inj h
    simp [elem,start,H.1,H.2,opened]
  · have H : P.begin (Q.edge i)=Q.vertex i.succ ∧ P.finish (Q.edge i)=Q.vertex i.castSucc := Prod.mk.inj h
    have HN : Q.vertex i.succ ≠ Q.vertex i.castSucc := fun hh =>
      (ne_of_gt Fin.castSucc_lt_succ) (Q.vertex.injective hh)
    simp [elem,start,H.1,H.2,HN]

theorem elem_stop (i : Fin Q.length) : P.stop (elem P Q i)=Q.vertex i.succ := by
  obtain (h|h) := Q.adjacent i
  · have H := Prod.mk.inj h
    simp [elem,stop,H.1,H.2,opened]
  · have H : P.begin (Q.edge i)=Q.vertex i.succ ∧ P.finish (Q.edge i)=Q.vertex i.castSucc := Prod.mk.inj h
    have HN : Q.vertex i.succ ≠ Q.vertex i.castSucc := fun hh =>
      (ne_of_gt Fin.castSucc_lt_succ) (Q.vertex.injective hh)
    simp [elem,stop,H.1,H.2,HN]

def word : List (Atom (A:=A)) := List.ofFn (elem P Q)

theorem word_nonempty : word P Q≠[] := by
  intro h
  have H := congrArg List.length h
  simp [word] at H
  exact Q.positive.ne' H

theorem word_mem_edges (a : A) :
    (∃ p ∈ word P Q, p.1=a) ↔ a∈Q.edges := by
  rw [Q.mem_edges]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨i,he⟩
  · rintro ⟨i,rfl⟩
    exact ⟨elem P Q i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

theorem word_chain : (word P Q).IsChain (fun a b => P.stop a=P.start b) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  unfold word at hi ⊢
  simp only [List.getElem_ofFn,elem_stop,elem_start]
  exact congrArg Q.vertex (Fin.ext rfl)

theorem word_head : P.beginWord (word P Q)=some s := by
  let i : Fin Q.length := ⟨0,Q.positive⟩
  have h : (word P Q).head?=some (elem P Q i) := by
    rw [List.head?_eq_getElem?,word,List.getElem?_ofFn,dite_eq_left Q.positive]
  cases hW : word P Q with
  | nil => exact (word_nonempty P Q hW).elim
  | cons a r =>
    rw [hW] at h
    have he := Option.some.inj h
    simp only [beginWord,he,elem_start]
    exact congrArg some (Q.first)

theorem word_last : P.finishWord (word P Q)=some t := by
  have hP := Q.positive
  have H (l : List (Atom (A:=A))) : P.finishWord l = (l.getLast?).map P.stop := by
    induction l with
    | nil => rfl
    | cons p r ih => cases r <;> first | rfl | exact ih
  rw [H,List.getLast?_eq_some_getLast (word_nonempty P Q),show
    (word P Q).getLast (word_nonempty P Q)=elem P Q ⟨Q.length-1,by omega⟩ from List.getLast_ofFn _]
  have he : (⟨Q.length-1,by omega⟩ : Fin Q.length).succ=Fin.last Q.length := Fin.ext (by
    change Q.length - 1 + 1 = Q.length
    omega)
  simp only [Option.map_some,elem_stop,he,Q.last]

theorem word_tags : P.tags (word P Q)=List.ofFn Q.vertex := by
  have H (l : List (Atom (A:=A))) (p : Atom (A:=A)) (he : l.head?=some p) :
      P.tags l=P.start p::l.map P.stop := by
    cases l with
    | nil => cases he
    | cons q r =>
      cases Option.some.inj he
      rfl
  have he : (word P Q).head?=some (elem P Q ⟨0,Q.positive⟩) := by
    rw [List.head?_eq_getElem?,word,List.getElem?_ofFn,dite_eq_left Q.positive]
  rw [H _ _ he,List.ofFn_succ]
  simp only [elem_start,word,List.map_ofFn,Function.comp_def,elem_stop]
  rfl

theorem word_valid : P.Word (word P Q) := by
  apply P.word_of_chain (word_nonempty P Q) (word_chain P Q)
  · rw [word_tags]
    exact List.nodup_ofFn.mpr Q.vertex.injective
  · unfold word
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr Q.edge.injective

theorem word_junction (x : L) : x∈P.junctionLabels (word P Q) ↔ Q.Interior x := by
  have hL : (word P Q).length=Q.length := List.length_ofFn
  rw [P.junctionLabels_dropLast,List.dropLast_eq_take,hL]
  constructor
  · intro hm
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,haa⟩ := List.mem_take_iff_getElem.mp ha
    have H := Nat.lt_of_lt_of_le hi (min_le_left ..)
    let k : Fin Q.length := ⟨i,by
      have hp := Q.positive
      omega⟩
    have hA : elem P Q k=a := (List.getElem_ofFn _).symm.trans haa
    have h0 : k.succ≠0 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_succ,Fin.val_zero] at this
      omega
    have h1 : k.succ≠Fin.last Q.length := by
      intro h
      have h := congrArg Fin.val h
      change i+1=Q.length at h
      omega
    exact ⟨k.succ,h0,h1,(elem_stop P Q k).symm.trans ((congrArg P.stop hA).trans he)⟩
  · rintro ⟨i,hi,hl,hr⟩
    let j := i.pred hi
    have H : j.succ=i := Fin.succ_pred i hi
    have hh : j.val<Q.length-1 := by
      have hL : i.val ≠ Q.length := fun h => hl (Fin.ext h)
      have hi' := i.isLt
      have hj' : j.val+1=i.val := congrArg Fin.val H
      omega
    refine List.mem_map.mpr ⟨elem P Q j,?_,(elem_stop P Q j).trans (H ▸ hr.symm).symm⟩
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j.val,lt_min hh (by simpa only [word,List.length_ofFn] using j.isLt),?_⟩
    exact List.getElem_ofFn _

end OpenPath

variable {V E : Type*} (G : Graph V E) (F : Finset E)

def activeGraph : Graph V F := ⟨fun e => G.ends e.val⟩

/-- A real graph-theoretic subdivision by the opened planarization graph.
Crossing mouths are vertices, and the two local diagonals at every
recorded crossing are new genuine graph edges. -/
structure OpenedSubdivision where
  S : Subdivision (activeGraph G F) P.opened
  cover : ∀ a : A, ∃ e : F, a∈(S.wire e).edges
  no_self_event : ∀ (k : Fin m) (e : F), P.left k ∈ (S.wire e).edges →
    P.right k ∉ (S.wire e).edges

namespace OpenedSubdivision
variable {P G F} (D : P.OpenedSubdivision G F)

def owner (a : A) : F := Classical.choose (D.cover a)

theorem owner_mem (a : A) : a∈(D.S.wire (D.owner a)).edges :=
  Classical.choose_spec (D.cover a)

theorem owner_unique (a : A) (e : F) (h : a ∈ (D.S.wire e).edges) : D.owner a=e := by
  by_contra hn
  exact (Finset.disjoint_left.mp (D.S.edge_disjoint _ _ hn)) (D.owner_mem a) h

theorem crossing_owners (k : Fin m) : D.owner (P.left k)≠D.owner (P.right k) := by
  intro h
  have H := D.owner_mem (P.right k)
  rw [← h] at H
  exact D.no_self_event k _ (D.owner_mem (P.left k)) H

def routes : Plan P G F where
  vertex := D.S.branch
  owner := D.owner
  cross_owners := D.crossing_owners
  route := fun e => OpenPath.word P (D.S.wire e)
  valid := fun e => OpenPath.word_valid P (D.S.wire e)
  begins := fun e => OpenPath.word_head P (D.S.wire e)
  finishes := fun e => OpenPath.word_last P (D.S.wire e)
  piece_owner := fun e p hp => D.owner_unique p.1 e
    ((OpenPath.word_mem_edges P (D.S.wire e) p.1).mp ⟨p,hp,rfl⟩)
  uses_left := fun k => (OpenPath.word_mem_edges P (D.S.wire (D.owner (P.left k))) (P.left k)).mpr
    (D.owner_mem (P.left k))
  uses_right := fun k => (OpenPath.word_mem_edges P (D.S.wire (D.owner (P.right k))) (P.right k)).mpr
    (D.owner_mem (P.right k))
  junctions_not_vertices := fun e v he => D.S.interior_avoids_branch e v
    ((OpenPath.word_junction P (D.S.wire e) _).mp he)
  junctions_distinct := fun e f h j he hf => D.S.internal_disjoint e f h j
    ((OpenPath.word_junction P (D.S.wire e) j).mp he) ((OpenPath.word_junction P (D.S.wire f) j).mp hf)

def recover : Drawing G F := D.routes.drawing

theorem recover_crossings : D.recover.crossings=m := rfl
theorem recover_pair (k : Fin m) :
    (D.recover.event k).first=D.owner (P.left k) ∧ (D.recover.event k).second=D.owner (P.right k) :=
  ⟨rfl,rfl⟩

theorem recover_cost (w : E→ℕ) :
    D.recover.certificate.cost w =
      (List.ofFn (fun k : Fin m => w (D.owner (P.left k)).val * w (D.owner (P.right k)).val)).sum := by
  change ((List.ofFn (fun k : Fin m => ((D.owner (P.left k)).val,(D.owner (P.right k)).val))).map
    (fun p => w p.1*w p.2)).sum = _
  rw [List.map_ofFn]
  rfl

end OpenedSubdivision

end
end Kuratowski.PL.FragmentRecovery.Pieces

#print axioms Kuratowski.PL.FragmentRecovery.Pieces.OpenPath.word_valid
#print axioms Kuratowski.PL.FragmentRecovery.Pieces.OpenPath.word_junction
#print axioms Kuratowski.PL.FragmentRecovery.Pieces.OpenedSubdivision.recover
#print axioms Kuratowski.PL.FragmentRecovery.Pieces.OpenedSubdivision.recover_cost

