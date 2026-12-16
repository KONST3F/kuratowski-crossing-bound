import SeamSplit

/-! A consecutive same-colour pair can be inserted for free: it bounds
a singleton face. Such temporary loops are removed at the end. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {E : Type}

theorem double_front (x : Option E) (w : List (Option E)) (P : Bag E)
    (h : Real (w::P)) : Real ((x::x::w)::P) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨A,Q,hw,rfl,rfl⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨v,hv⟩ := fresh_slot S.W.flatten
  obtain ⟨u,hu'⟩ := fresh_slot (v::S.W.flatten)
  have ⟨huv,hu⟩ := not_or.mp (mt List.mem_cons.mpr hu')
  obtain ⟨U,hU,eU,_⟩ := S.pad_front _ Q hw u hu
  let W := (u::v::A)::Q
  have p : W.flatten.Perm (u::v::S.W.flatten) := by rw [hw]; exact .refl _
  have con : SpanningExtraction.Connected W ((u,v)::S.ps) := by
    refine connect_extras p (.edge List.mem_cons_self) ?_ ?_
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (S.words A
        (by rw [hw]; exact List.mem_cons_self))
      exact ⟨a,by rw [hw]; exact List.mem_append_left _ ha,
        .vertex ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
          List.mem_cons_self⟩⟩
    · intro a ha b hb
      refine transport ?_ (fun _ h => .edge (List.mem_cons_of_mem _ h)) (S.conn _ ha _ hb)
      intro w hw' c hc e he
      rw [hw] at hw'
      rcases List.mem_cons.mp hw' with rfl|hw'
      · exact .vertex ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)⟩
      · exact .vertex ⟨w,List.mem_cons_of_mem _ hw',hc,he⟩
  have aw : (weave ((u,v)::S.ps) (faceArcs W)).Perm (faceArcs ([v]::U.faces)) := by
    have j := (join_book u v A [] Q (by simpa [hw] using hu)
        (by simpa [hw] using hv)).map (mapSource (swapDart u v))
    rw [edge_source_swap_inverse] at j
    have p' : ((u::A)::[v]::Q).Perm ([v]::(u::A)::Q) := .swap _ _ _
    rw [weave_cons_pair]
    refine (weave_preserves_perm S.ps (j.symm.trans (p'.flatMap_right cycleArcs))).trans ?_
    have ur := U.arcs
    rw [hU,eU,weave_is_treeMate] at ur
    rw [weave_is_treeMate]
    change (((v,v)::faceArcs ((u::A)::Q)).map _).Perm ((v,v)::faceArcs U.faces)
    rw [List.map_cons]
    have vf : mapSource (treeMate S.ps) (v,v) = (v,v) :=
      Prod.ext (treeMate_fixed (fun m => hv (S.ps_in m))) rfl
    rw [vf]
    exact ur.cons _
  have eu : ([v]::U.faces).length + W.length = S.ps.length + 3 := by
    have e := U.euler
    rw [hU,eU] at e
    simp only [W,List.length_cons] at e ⊢
    omega
  have words : ∀ w ∈ W, w≠[] := by
    intro w hw'
    rcases List.mem_cons.mp hw' with rfl|hw'
    · simp
    · exact S.words _ (by rw [hw]; exact List.mem_cons_of_mem _ hw')
  have fs : ∀ w ∈ [v]::U.faces, w≠[] := by
    intro w hw'
    rcases List.mem_cons.mp hw' with rfl|hw'
    · simp
    · exact U.ne _ hw'
  let T := S.add x u v hu hv huv W _ p words fs con aw eu
  have hu' : T.ink u = x := by simp [T,Scene.add]
  have hv' : T.ink v = x := by simp [T,Scene.add]
  have hk : ∀ a ∈ S.W.flatten, T.ink a = S.ink a := by
    intro a ha
    simp [T,Scene.add,show a≠u from fun h => hu (h ▸ ha),show a≠v from fun h => hv (h ▸ ha)]
  have ha : A.map T.ink = A.map S.ink :=
    List.map_congr_left (fun c h => hk c (by rw [hw]; exact List.mem_append_left _ h))
  have hq : Q.map (List.map T.ink) = Q.map (List.map S.ink) :=
    maps_kept (fun c h => hk c (by rw [hw]; exact List.mem_append_right _ h))
  refine ⟨α,d,i,T,?_⟩
  change ((u::v::A).map T.ink :: Q.map (List.map T.ink)).Perm _
  simp [hu',hv',ha,hq]

theorem double (x:Option E) (A B:List (Option E)) (P:Bag E) (h:Real ((A++B)::P)) :
    Real ((A++x::x::B)::P) := by
  have h₁ := double_front x _ _ (Real.rotate A B P h)
  exact Real.rotate (x::x::B) A P h₁

end
end Kuratowski.Rotation.Painted
