import SpliceNative
import Kuratowski.SeamDecorated

namespace Kuratowski.Rotation.Painted
open Classical SupportCuts
open scoped BigOperators
noncomputable section
variable {V E : Type} {G : Graph V E} {F : Finset E}

def normalRow (D : Decorated G F) (v : V) : List (Option F) :=
  (D.darts.word (D.tags.normal (.inl v))).map D.read.colour

theorem normalRow_incidence (D : Decorated G F) (v : V) : IncidenceRow G F v (normalRow D v) := by
  intro e
  unfold normalRow incidences endsCount
  rw [List.map_map]
  have h := D.read.original v e
  unfold PlanarizationSeed.TaggedVertices.hits at h
  convert h using 2
  apply List.map_congr_left
  intro d hd
  by_cases q : D.read.colour d = some e <;> simp [q]

def bends (D : Decorated G F) : List (Option F) :=
  ((@Finset.univ D.B D.finiteB).toList).map (fun b => (D.read.bend b).choose)

def turns (D : Decorated G F) : List (Option F × Option F) :=
  (Finset.univ : Finset (Fin D.m)).toList.map (fun k => (D.read.a k,D.read.b k))

theorem turns_proper (D : Decorated G F) : ∀ p ∈ turns D, proper p := by
  intro p hp
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
  exact D.read.distinct k

theorem tab_turns (D : Decorated G F) (w : E → ℕ) :
    tab (fun e => w e.val) (turns D) = D.bill w := by
  simp only [tab,turns,List.map_map,Function.comp_def,Decorated.bill]
  have h (s : Finset (Fin D.m)) (f : Fin D.m → ℕ) :
      (s.toList.map f).sum = ∑ i ∈ s, f i := by
    refine Finset.cons_induction ?_ ?_ s
    · simp
    · intro a t ha ih
      have hh : (Finset.cons a t ha).toList.Perm (a::t.toList) := by
        apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr
        · intro k
          simp
        · exact List.nodup_cons.mpr ⟨by simpa using ha,Finset.nodup_toList _⟩
      rw [(hh.map f).sum_eq, List.map_cons,List.sum_cons,ih,Finset.sum_cons]
  rw [h]
  rfl

private theorem list_disjoint_map_sum {A B : Type} (x : List A) (y : List B) :
    List.Disjoint (x.map (@Sum.inl A B)) (y.map (@Sum.inr A B)) := by
  intro a ha hb
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,_,h⟩ := List.mem_map.mp hb
  cases h

theorem decorated_reorder (D : Decorated G F) (vs : List V) (hv : vs.Nodup)
    (hu : ∀ v, v ∈ vs) :
    Real (vs.map (normalRow D) ++ (bends D).map bend ++ (turns D).map turn) := by
  let : DecidableEq D.α := D.deq
  let bs : List D.B := (@Finset.univ D.B D.finiteB).toList
  let cs : List (Fin D.m) := Finset.univ.toList
  let os : List (V⊕D.B) := vs.map Sum.inl ++ bs.map Sum.inr
  let ls : List ((V⊕D.B)⊕Fin D.m) := os.map Sum.inl ++ cs.map Sum.inr
  have hn : ls.Nodup := by
    have ho : os.Nodup := List.nodup_append.mpr
      ⟨hv.map Sum.inl_injective, (Finset.nodup_toList _).map Sum.inr_injective,
        fun _ ha _ hb he => list_disjoint_map_sum _ _ ha (he.symm ▸ hb)⟩
    exact List.nodup_append.mpr
      ⟨ho.map Sum.inl_injective, (Finset.nodup_toList _).map Sum.inr_injective,
        fun _ ha _ hb he => list_disjoint_map_sum _ _ ha (he.symm ▸ hb)⟩
  have hm (x : (V⊕D.B)⊕Fin D.m) : x ∈ ls := by
    rcases x with (v|b)|k
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,hu v,rfl⟩),rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,by simp [bs],rfl⟩),rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,by simp [cs],rfl⟩)
  let f : ((V⊕D.B)⊕Fin D.m) → List D.α := D.darts.word ∘ D.tags.tag.symm
  have hfnd : D.fs.Nodup := by
    apply List.Pairwise.imp_of_mem _ (List.nodup_flatten.mp D.book.wordNodup).2
    intro a b ha _ hab heq
    subst b
    cases a with
    | nil => exact D.book.words_nonempty _ ha rfl
    | cons z zs =>
      have hz : z ∈ z::zs := by simp
      exact hab hz hz
  have hperm : D.fs.Perm (ls.map f) := by
    apply (List.perm_ext_iff_of_nodup hfnd (hn.map (D.darts.word_inj.comp D.tags.tag.symm.injective))).mpr
    · intro u
      constructor
      · intro hu'
        obtain ⟨v,hv⟩ := D.read.exhaustive _ hu'
        refine List.mem_map.mpr ⟨D.tags.tag v,hm _,?_⟩
        simpa [f] using hv
      · intro h
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
        exact D.darts.word_mem _
  apply (of_decorated D).perm
  have h := hperm.map (List.map D.read.colour)
  refine h.trans (List.Perm.of_eq ?_)
  simp only [ls,os,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  congr 1
  apply congrArg₂ List.append
  · simp only [bends,List.map_map]
    apply List.map_congr_left
    intro b _
    exact (D.read.bend b).choose_spec
  · simp only [turns,List.map_map]
    apply List.map_congr_left
    intro k _
    exact D.read.turns k

end
end Kuratowski.Rotation.Painted
