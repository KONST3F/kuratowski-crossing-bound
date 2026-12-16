import SeamDouble

/-! Follow a paid guide through one incident ribbon. The ribbon is
contracted, its two old darts now being blank inactive slots. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {α E : Type} [DecidableEq α]

theorem swap_comm (a b : α) : swapDart a b = swapDart b a := by
  funext x
  by_cases ha : x = a
  · subst x; rw [swapDart_left,swapDart_right]
  by_cases hb : x = b
  · subst x; rw [swapDart_right,swapDart_left]
  rw [swapDart_of_ne _ _ _ ha hb,swapDart_of_ne _ _ _ hb ha]

theorem Scene.orient (S : Scene α E) (u : α) (h : u ∈ pairedDarts S.ps) :
    ∃ (T : Scene α E) (v : α) (ps : List (α×α)),
      T.W = S.W ∧ T.ink = S.ink ∧ T.ps = (u,v)::ps := by
  obtain ⟨⟨a,b⟩,hp,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨L,R,he⟩ := List.append_of_mem hp
  let ps := L++R
  have p : S.ps.Perm ((a,b)::ps) := by rw [he]; exact List.perm_middle
  have f : (pairedDarts ((a,b)::ps)).Nodup :=
    (p.flatMap_right _).nodup S.fresh
  have ar := S.arcs
  rw [weave_disjoint_perm p S.fresh] at ar
  have eu : S.faces.length + S.W.length = ((a,b)::ps).length+2 := by
    rw [← p.length_eq]; exact S.euler
  rcases List.mem_cons.mp hd with ha|hb
  · change u=a at ha; subst u
    refine ⟨{
      S with
      ps := (a,b)::ps
      fresh := f
      fit := fun e he => S.fit e (p.mem_iff.mpr he)
      conn := fun x hx y hy => transport
        (fun w hw _ hc _ hd => .vertex ⟨w,hw,hc,hd⟩)
        (fun e he => .edge (p.mem_iff.mp he)) (S.conn x hx y hy)
      arcs := ar
      euler := eu
      paired := fun e he => S.paired e (p.mem_iff.mpr he)
      covered := fun c hc hi => (p.flatMap_right _).mem_iff.mp (S.covered c hc hi)
    },b,ps,rfl,rfl,rfl⟩
  · have hb' : u=b := List.mem_singleton.mp hb
    subst u
    have pe : (pairedDarts ((a,b)::ps)).Perm (pairedDarts ((b,a)::ps)) :=
      .swap b a (pairedDarts ps)
    have arc : (weave ((b,a)::ps) (faceArcs S.W)).Perm (faceArcs S.faces) := by
      rw [weave_cons_pair] at ar ⊢
      change (weave ps ((faceArcs S.W).map (mapSource (swapDart b a)))).Perm _
      rw [swap_comm]; exact ar
    refine ⟨{
      S with
      ps := (b,a)::ps
      fresh := pe.nodup f
      fit := ?_
      conn := ?_
      arcs := arc
      euler := eu
      paired := ?_
      covered := fun c hc hi => pe.mem_iff.mp ((p.flatMap_right _).mem_iff.mp (S.covered c hc hi))
    },a,ps,rfl,rfl,rfl⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl|hs
      · obtain ⟨ha,hb,hn⟩ := S.fit _ hp
        exact ⟨hb,ha,Ne.symm hn⟩
      · exact S.fit _ (p.mem_iff.mpr (List.mem_cons_of_mem _ hs))
    · intro x hx y hy
      refine transport (fun w hw _ hc _ hd => .vertex ⟨w,hw,hc,hd⟩) ?_ (S.conn x hx y hy)
      intro e he'
      rcases List.mem_cons.mp (p.mem_iff.mp he') with rfl|hs
      · exact .symm (.edge List.mem_cons_self)
      · exact .edge (List.mem_cons_of_mem _ hs)
    · intro e he'
      rcases List.mem_cons.mp he' with rfl|hs
      · exact (S.paired _ hp).symm
      · exact S.paired _ (p.mem_iff.mpr (List.mem_cons_of_mem _ hs))

theorem Scene.join_raw [Infinite α] (S : Scene α E) (u v : α) (ps : List (α×α)) (A B : List α)
    (P : FaceBook α) (hw : S.W = (u::A)::(v::B)::P) (he : S.ps = (u,v)::ps) :
    Real ((none::(B.map S.ink ++ none::A.map S.ink))::P.map (List.map S.ink)) := by
  let W := (u::(B++v::A))::P
  let col := fun y => if y=u ∨ y=v then none else S.ink y
  have p : S.W.flatten.Perm (u::v::(A++B++P.flatten)) := by
    rw [hw]
    simp only [List.flatten_cons,List.cons_append,List.append_assoc]
    exact List.perm_middle.cons _
  have q : W.flatten.Perm (u::v::(A++B++P.flatten)) := by
    simp only [W,List.flatten_cons,List.cons_append,List.append_assoc]
    refine (List.perm_middle.cons _).trans ?_
    have h : (B++(A++P.flatten)).Perm (A++(B++P.flatten)) := by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact (h.cons _).cons _
  have f := p.nodup S.clean
  have hu : u ∉ A++B++P.flatten :=
    fun m => f.notMem (List.mem_cons_of_mem _ m)
  have hv : v ∉ A++B++P.flatten := (List.nodup_cons.mp f).2.notMem
  have hc : ∀ a ∈ A++B++P.flatten, col a = S.ink a := by
    intro a ha
    simp [col,show a≠u from fun h => hu (h ▸ ha),show a≠v from fun h => hv (h ▸ ha)]
  have fr : (u::v::pairedDarts ps).Nodup := by have m := S.fresh; rw [he] at m; exact m
  have kept : ∀ a ∈ pairedDarts ps, col a = S.ink a := by
    intro a ha
    have hu' : a≠u := by intro h; exact fr.notMem (List.mem_cons_of_mem _ (h ▸ ha))
    have hv' : a≠v := by intro h; exact (List.nodup_cons.mp fr).2.notMem (h ▸ ha)
    simp [col,hu',hv']
  have con : SpanningExtraction.Connected W ps := by
    have t := p.trans q.symm
    intro a ha b hb
    have c := S.conn a (t.mem_iff.mpr ha) b (t.mem_iff.mpr hb)
    refine transport ?_ ?_ c
    · intro w hw' x hx y hy
      rw [hw] at hw'
      rcases List.mem_cons.mp hw' with rfl|hw'
      · exact .vertex ⟨_,List.mem_cons_self,by simp at hx ⊢; tauto,by simp at hy ⊢; tauto⟩
      rcases List.mem_cons.mp hw' with rfl|hw'
      · exact .vertex ⟨_,List.mem_cons_self,by simp at hx ⊢; tauto,by simp at hy ⊢; tauto⟩
      exact .vertex ⟨w,List.mem_cons_of_mem _ hw',hx,hy⟩
    · intro e h
      rw [he] at h
      rcases List.mem_cons.mp h with rfl|h
      · exact .vertex ⟨_,List.mem_cons_self,List.mem_cons_self,by simp⟩
      · exact .edge h
  have ar : (weave ps (faceArcs W)).Perm (faceArcs S.faces) := by
    have a := S.arcs
    rw [hw,he,weave_cons_pair] at a
    exact (weave_preserves_perm ps (join_book u v A B P hu hv).symm).trans a
  have eu : S.faces.length + W.length = ps.length+2 := by
    have e := S.euler
    rw [hw,he] at e
    simp only [W,List.length_cons] at e ⊢
    omega
  have words : ∀ w ∈ W, w≠[] := by
    intro w hw'
    rcases List.mem_cons.mp hw' with rfl|hw'
    · simp
    · exact S.words _ (by rw [hw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw'))
  have pa : ∀ e ∈ ps, e ∈ S.ps := by rw [he]; exact fun _ h => List.mem_cons_of_mem _ h
  have fit : admissiblePairs W.flatten ps := by
    intro e h
    obtain ⟨a,b,c⟩ := S.fit _ (pa e h)
    exact ⟨(p.trans q.symm).mem_iff.mp a,(p.trans q.symm).mem_iff.mp b,c⟩
  have paired : ∀ e ∈ ps, col e.1 = col e.2 := by
    intro e h
    rw [kept _ (List.mem_flatMap.mpr ⟨e,h,List.mem_cons_self⟩ : e.1 ∈ pairedDarts ps),
        kept _ (List.mem_flatMap.mpr ⟨e,h,List.mem_cons_of_mem _ List.mem_cons_self⟩ :
          e.2 ∈ pairedDarts ps)]
    exact S.paired _ (pa _ h)
  have cov : ∀ a ∈ W.flatten, col a ≠ none → a ∈ pairedDarts ps := by
    intro a ha hi
    have na : a≠u := by intro h; subst a; simp [col] at hi
    have nb : a≠v := by intro h; subst a; simp [col] at hi
    have hi' : S.ink a ≠ none := by simpa [col,na,nb] using hi
    have hm := S.covered _ ((p.trans q.symm).mem_iff.mpr ha) hi'
    rw [he] at hm
    change a ∈ u::v::pairedDarts ps at hm
    simpa [na,nb] using hm
  let T : Scene α E := ⟨W,ps,S.faces,col,q.symm.nodup f,words,by simp [W],
    (List.nodup_cons.mp (List.nodup_cons.mp fr).2).2,fit,con,S.ne,ar,eu,paired,cov⟩
  have hA : A.map col = A.map S.ink := List.map_congr_left fun c h =>
    hc c (List.mem_append_left _ (List.mem_append_left _ h))
  have hB : B.map col = B.map S.ink := List.map_congr_left fun c h =>
    hc c (List.mem_append_left _ (List.mem_append_right _ h))
  have hP : P.map (List.map col) = P.map (List.map S.ink) :=
    maps_kept (fun c h => hc c (List.mem_append_right _ h))
  refine ⟨α,inferInstance,inferInstance,T,?_⟩
  change ((u::(B++v::A)).map col :: P.map (List.map col)).Perm _
  have cu : col u = none := by simp [col]
  have cv : col v = none := by simp [col]
  simp [cu,cv,hA,hB,hP]

theorem contract (g:E) (A:List (Option E)) (R:Bag E) (quiet:some g ∉ A)
    (h:Real ((some g::A)::R)) :
    ∃ (B C:List (Option E)) (P:Bag E), R.Perm ((B++some g::C)::P) ∧
      Real ((none::(C++B)++none::A)::P) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨w,Q,hw,hi,rfl⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨u,D,rfl,hu,rfl⟩ := List.map_eq_cons_iff.mp hi
  have hc := S.covered u (by rw [hw]; simp) (by simp [hu])
  obtain ⟨T,v,ps,ht,et,ep⟩ := S.orient u hc
  have huv : (u,v) ∈ T.ps := by rw [ep]; exact List.mem_cons_self
  obtain ⟨_,hv,hn⟩ := T.fit _ huv
  have hvc : S.ink v = some g := by
    rw [← et]
    exact (T.paired _ huv).symm.trans ((congrFun et u).trans hu)
  have vn : v ∉ D := fun hm => quiet (List.mem_map.mpr ⟨v,hm,hvc⟩)
  have vm : v ∈ Q.flatten := by
    rw [ht,hw] at hv
    have ne : v ≠ u := Ne.symm hn
    simpa [vn,ne] using hv
  obtain ⟨M,hm,hv'⟩ := List.mem_flatten.mp vm
  obtain ⟨B,C,rfl⟩ := List.append_of_mem hv'
  obtain ⟨L,F,hq⟩ := List.append_of_mem hm
  let P := L++F
  have pm : Q.Perm ((B++v::C)::P) := by rw [hq]; exact List.perm_middle
  let U := T.reorder ((B++v::C)::(u::D)::P)
    (by rw [ht,hw]; exact (pm.cons _).trans (.swap _ _ _))
  let V := U.rotated B (v::C) ((u::D)::P) rfl
  let Z := V.reorder ((u::D)::(v::(C++B))::P) (.swap _ _ _)
  have z : Z.ink = S.ink := et
  refine ⟨B.map S.ink,C.map S.ink,P.map (List.map S.ink),?_,?_⟩
  · simpa [hvc] using pm.map (List.map S.ink)
  · have j := Z.join_raw u v ps D (C++B) P rfl ep
    simpa [z] using j

end
end Kuratowski.Rotation.Painted
