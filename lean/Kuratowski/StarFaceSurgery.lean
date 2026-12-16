import Kuratowski.ConnectedFaceBound

/-! Exact simultaneous removal of the ribbons around one vertex at the
face-word level, retaining their now-inactive dart slots. -/
namespace Kuratowski.Rotation.StarFaceSurgery
open scoped Classical
noncomputable section
variable {A : Type}

structure Row (A : Type) where
  center : A
  outer : A
  middle : List A

def chunk (r n : Row A) : List (A×A) :=
  (r.outer,n.center)::pathArcs n.center r.middle r.outer

def chain (r : Row A) (ts : List (Row A)) (seed : Row A) : List (A×A) :=
  match ts with
  | [] => chunk r seed
  | n::rest => chunk r n ++ chain n rest seed

def centers (r : Row A) (ts : List (Row A)) : List A := r.center::ts.map Row.center

def middleRev (r : Row A) (ts : List (Row A)) : List A :=
  ts.reverse.flatMap (fun s => s.middle++[s.outer]) ++ r.middle

def exterior (r : Row A) (ts : List (Row A)) : List A := r.outer::middleRev r ts

theorem middleRev_cons (r n : Row A) (ts : List (Row A)) :
    middleRev r (n::ts)=middleRev n ts++n.outer::r.middle := by
  simp [middleRev,List.reverse_cons,List.flatMap_append,List.append_assoc]

def Flips (s : A → A) (rows : List (Row A)) :=
  ∀ r∈rows, s r.center=r.outer ∧ s r.outer=r.center ∧ ∀ x∈r.middle,s x=x

theorem two_canopy_paths (s : A → A) (r : Row A) (ts : List (Row A)) (seed : Row A)
    (hr : Flips s (r::ts)) (hSeed : s seed.center=seed.outer) :
    ((chain r ts seed).map (mapSource s)).Perm
      (pathArcs r.center (ts.map Row.center) seed.center ++
       pathArcs seed.outer (middleRev r ts) r.outer) := by
  induction ts generalizing r with
  | nil =>
    have h := hr r List.mem_cons_self
    simp [chain,chunk,middleRev,mapSource,h.2.1,hSeed,mapSource_pathArcs _ _ _ _ h.2.2,pathArcs]
  | cons n ts ih =>
    have hR := hr r List.mem_cons_self
    have hN := hr n (List.mem_cons_of_mem _ List.mem_cons_self)
    have hRest : Flips s (n::ts) := fun w hw => hr w (List.mem_cons_of_mem _ hw)
    have hIt := ih n hRest
    simp only [chain,chunk,List.map_append,List.map_cons,mapSource,hR.2.1,
      mapSource_pathArcs _ _ _ _ hR.2.2,hN.1,List.map_cons,pathArcs,middleRev_cons,pathArcs_break]
    have H := hIt.append_left (pathArcs n.outer r.middle r.outer)
    apply (H.cons _).trans
    apply List.Perm.cons
    let a := pathArcs n.outer r.middle r.outer
    let b := pathArcs n.center (ts.map Row.center) seed.center
    let c := pathArcs seed.outer (middleRev n ts) n.outer
    change (a++(b++c)).Perm (b++(c++a))
    exact List.perm_append_comm.trans (by rw [List.append_assoc])

theorem canopy_at_cut (s : A → A) (r : Row A) (ts : List (Row A))
    (h : Flips s (r::ts)) :
    ((chain r ts r).map (mapSource s)).Perm (faceArcs [centers r ts,exterior r ts]) := by
  simpa [faceArcs,cycleArcs,centers,exterior] using
    two_canopy_paths s r ts r h (h r List.mem_cons_self).1

private theorem fixed_book (s : A → A) (F : FaceBook A)
    (h : ∀ a∈F.flatten,s a=a) :
    (faceArcs F).map (mapSource s)=faceArcs F := by
  conv_rhs => rw [← List.map_id (faceArcs F)]
  apply List.map_congr_left
  rintro ⟨a,b⟩ hx
  obtain ⟨W,hW,hx⟩ := List.mem_flatMap.mp hx
  have ha := (mem_cycleArcs hx).1
  simp [mapSource,h a (List.mem_flatten.mpr ⟨W,hW,ha⟩)]

/-- Genuine star faces become one isolated center face and one outside
face, keeping every actual outside dart in its exact cyclic order. -/
theorem deactivate_star (s : A → A) (F R : FaceBook A) (r : Row A) (ts : List (Row A))
    (hBook : (faceArcs F).Perm (chain r ts r ++ faceArcs R))
    (h : Flips s (r::ts)) (hR : ∀ d∈R.flatten,s d=d) :
    ((faceArcs F).map (mapSource s)).Perm (faceArcs (centers r ts::exterior r ts::R)) := by
  apply (hBook.map _).trans
  rw [List.map_append,fixed_book s R hR]
  simpa [faceArcs,List.append_assoc] using (canopy_at_cut s r ts h).append (List.Perm.refl (faceArcs R))

private theorem source_unique (R : List (A×A)) (h : (R.map Prod.fst).Nodup)
    {a b c : A} (h₁ : (a,b)∈R) (h₂ : (a,c)∈R) : b=c := by
  induction R with
  | nil => simp at h₁
  | cons p R ih =>
    obtain ⟨hp,hN⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp h₁ with e₁|e₁ <;> rcases List.mem_cons.mp h₂ with e₂|e₂
    · exact congrArg Prod.snd (e₁.trans e₂.symm)
    · exact (hp (List.mem_map.mpr ⟨(a,c),e₂,show a=p.1 from congrArg Prod.fst e₁⟩)).elim
    · exact (hp (List.mem_map.mpr ⟨(a,b),e₁,show a=p.1 from congrArg Prod.fst e₂⟩)).elim
    · exact ih hN e₁ e₂

private theorem map_src_faceArcs_local (F : FaceBook A) :
    (faceArcs F).map Prod.fst=F.flatten := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    change ((cycleArcs f ++ faceArcs F).map Prod.fst)=f++F.flatten
    rw [List.map_append,map_src_cycleArcs,ih]

/-- Cut a faces list at a specified genuine successor arc, preserving both
the old face and the completely untouched rest. -/
theorem peel_at_arc (F : FaceBook A) (a b : A) (hn : a≠b) (hN : F.flatten.Nodup)
    (hArc : (a,b)∈faceArcs F) :
    ∃ (old : List A) (P : List A) (rest : FaceBook A),
      F.Perm (old::rest) ∧ old.Perm (a::b::P) ∧
      ((a,b)∈cycleArcs old) ∧
       (faceArcs F).Perm (((a,b)::pathArcs b P a)++faceArcs rest) := by
  obtain ⟨f,hf,hfa⟩ := List.mem_flatMap.mp hArc
  have ha := (mem_cycleArcs hfa).1
  obtain ⟨fr⟩ := Front.exists_of_mem (List.mem_flatten.mpr ⟨f,hf,ha⟩)
  have he : f=fr.original := shared_dart_same_face F f fr.original a hN hf fr.original_mem
    ha (by simp [Front.original])
  have hAn := fr.arc_perm.mem_iff.mp hArc
  have hSN := (fr.arc_perm.map Prod.fst).nodup_iff.mp
    (show ((faceArcs F).map Prod.fst).Nodup from by rwa [map_src_faceArcs_local])
  cases hT : fr.tail with
  | nil =>
    have hfr : fr.rotated=[a] := congrArg (List.cons a) hT
    have hh : (a,a)∈cycleArcs fr.rotated++faceArcs fr.rest := by
      rw [hfr]
      exact List.mem_append_left _ List.mem_cons_self
    have h := source_unique _ hSN hAn hh
    exact (hn h.symm).elim
  | cons x P =>
    have hfr : fr.rotated=a::x::P := congrArg (List.cons a) hT
    have hh : (a,x)∈cycleArcs fr.rotated++faceArcs fr.rest := by
      rw [hfr]
      exact List.mem_append_left _ List.mem_cons_self
    have h := source_unique _ hSN hAn hh
    subst x
    refine ⟨fr.original,P,fr.rest,fr.extracted,?_,he ▸ hfa,?_⟩
    · simpa only [hfr] using fr.rotated_perm
    · simpa only [hfr,cycleArcs,pathArcs] using fr.arc_perm

/-- Concatenated exclusive strips cover one face each; this produces the
actual row order, not a count-based rearrangement. -/
theorem allocate_strips (mate : A → A) (C : List A) (F : FaceBook A)
    (seed a : A) (ts : List A) (hN : F.flatten.Nodup)
    (hCut : (a::ts).Nodup) (hIn : ∀ a'∈a::ts,a'∈C)
    (hSeed : seed∈C) (hDisj : ∀ x∈C,∀ y∈C,mate x≠y)
    (hDistinct : ∀ x∈C,∀ y∈C,x≠y→∀ f∈F,mate x∈f→mate y∉f)
    (hArcs : ∀ q∈pathArcs a ts seed,(mate q.1,q.2)∈faceArcs F) :
    ∃ (r : Row A) (rs : List (Row A)) (rest : FaceBook A),
      (r::rs).map Row.center=a::ts ∧ (∀ t∈r::rs,t.outer=mate t.center) ∧
      F.length=(r::rs).length+rest.length ∧
      (faceArcs F).Perm (chain r rs ⟨seed,mate seed,[]⟩ ++ faceArcs rest) ∧
      (∀ w∈rest,w∈F) ∧
      (∀ a'∈a::ts,∀ w∈rest,mate a'∉w) ∧
      (∀ t∈r::rs,∃ w∈F, ∃ d : A, w.Perm (mate t.center::d::t.middle) ∧
        (mate t.center,d)∈cycleArcs w) := by
  induction ts generalizing a F with
  | nil =>
    have ha := hIn a List.mem_cons_self
    have hm : (mate a,seed)∈faceArcs F := hArcs (a,seed) List.mem_cons_self
    obtain ⟨old,P,rest,hFR,hP,hOle,hE⟩ := peel_at_arc F (mate a) seed (hDisj a ha seed hSeed) hN hm
    have ha' : mate a∈old := hP.mem_iff.mpr List.mem_cons_self
    have hNd := List.nodup_append.mp (hFR.flatten.nodup_iff.mp hN)
    let r : Row A := ⟨a,mate a,P⟩
    refine ⟨r,[],rest,rfl,?_,by simpa [Nat.add_comm] using hFR.length_eq,?_,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · rfl
      · simp at ht
    · exact hE
    · exact fun w hw => hFR.mem_iff.mpr (List.mem_cons_of_mem _ hw)
    · intro x hx w hw h
      have hh : x=a := List.mem_singleton.mp hx
      subst x
      exact hNd.2.2 _ ha' _ (List.mem_flatten.mpr ⟨w,hw,h⟩) rfl
    · intro t ht
      have ht' : t=r := List.mem_singleton.mp ht
      subst t
      exact ⟨old,hFR.mem_iff.mpr List.mem_cons_self,seed,hP,hOle⟩
  | cons n ts ih =>
    have ha := hIn a List.mem_cons_self
    have hn := hIn n (List.mem_cons_of_mem _ List.mem_cons_self)
    have hq : (mate a,n)∈faceArcs F := hArcs (a,n) List.mem_cons_self
    obtain ⟨old,P,Fs,hFR,hP,hOle,hE⟩ := peel_at_arc F (mate a) n (hDisj a ha n hn) hN hq
    have ha' : mate a∈old := hP.mem_iff.mpr List.mem_cons_self
    have hNd := List.nodup_append.mp (hFR.flatten.nodup_iff.mp hN)
    have hkeep (w : List A) (hw : w∈Fs) : w∈F :=
      hFR.mem_iff.mpr (List.mem_cons_of_mem _ hw)
    have hRest : ∀ q∈pathArcs n ts seed,(mate q.1,q.2)∈faceArcs Fs := by
      intro q hQ
      obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp (hArcs q (List.mem_cons_of_mem _ hQ))
      have hwm : mate q.1∈w := (mem_cycleArcs hh).1
      have hpc : q.1∈n::ts := List.mem_cons.mpr (mem_pathArcs hQ).1
      have hqo : q.1∈C := hIn _ (List.mem_cons_of_mem _ hpc)
      have hne : a≠q.1 := fun e => (List.nodup_cons.mp hCut).1 (e.symm ▸ hpc)
      rcases List.mem_cons.mp (hFR.mem_iff.mp hw) with h|h
      · exact (hDistinct a ha q.1 hqo hne old (hFR.mem_iff.mpr List.mem_cons_self) ha'
          (h ▸ hwm)).elim
      · exact List.mem_flatMap.mpr ⟨w,h,hh⟩
    obtain ⟨r,rs,rest,hr,hrm,hLen,hC,hrF,hAvoid,hRows⟩ := ih Fs n hNd.2.1
      (List.nodup_cons.mp hCut).2 (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy d f hf => hDistinct x hx y hy d f (hkeep f hf)) hRest
    let row : Row A := ⟨a,mate a,P⟩
    refine ⟨row,r::rs,rest,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [row,hr]
    · intro t ht
      rcases List.mem_cons.mp ht with (rfl|ht)
      · rfl
      · exact hrm t ht
    · have hL := hFR.length_eq
      simp only [List.length_cons] at *
      omega
    · have hrn : r.center=n := by simpa using congrArg List.head? hr
      have hE' := hE.trans (hC.append_left ((mate a,n)::pathArcs n P (mate a)))
      simpa [chain,chunk,row,hrn,List.append_assoc] using hE'
    · exact fun w hw => hkeep w (hrF w hw)
    · intro x hx w hw
      rcases List.mem_cons.mp hx with (rfl|hx)
      · intro h
        exact hNd.2.2 _ ha' _ (List.mem_flatten.mpr ⟨w,hrF w hw,h⟩) rfl
      · exact hAvoid x hx w hw
    · intro t ht
      rcases List.mem_cons.mp ht with (rfl|ht)
      · exact ⟨old,hFR.mem_iff.mpr List.mem_cons_self,n,hP,hOle⟩
      · obtain ⟨w,hw,d,hP,hM⟩ := hRows t ht
        exact ⟨w,hkeep w hw,d,hP,hM⟩

theorem chain_same_center (r : Row A) (ts : List (Row A)) (seed seed' : Row A)
    (h : seed.center=seed'.center) : chain r ts seed=chain r ts seed' := by
  induction ts generalizing r with
  | nil => simp [chain,chunk,h]
  | cons n ts ih => simp [chain,ih]

/-- Every named outer slot is present in the new outer face. -/
theorem exterior_outer_mem (r : Row A) (ts : List (Row A)) (x : Row A)
    (hx : x∈r::ts) : x.outer∈exterior r ts := by
  rcases List.mem_cons.mp hx with (rfl|hx)
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨x,by simpa using hx,List.mem_append_right _ List.mem_cons_self⟩

#print axioms allocate_strips
#print axioms deactivate_star
end
end Kuratowski.Rotation.StarFaceSurgery

