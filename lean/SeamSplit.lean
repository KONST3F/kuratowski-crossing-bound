import SeamAdd

/-! Splitting a word into two vertices joined by a fresh ribbon. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {α E : Type} [DecidableEq α]

theorem fresh_slot [Infinite α] (L : List α) : ∃ a : α, a ∉ L := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset L.toFinset
  exact ⟨a,by simpa using ha⟩

theorem Scene.split_raw [Infinite α] (S : Scene α E) (x : Option E)
    (A B : List α) (P : FaceBook α) (hw : S.W = (A++B)::P) :
    ∃ (T : Scene α E) (u v : α), T.W = (u::A)::(v::B)::P ∧ T.ps = (u,v)::S.ps ∧
      T.ink u = x ∧ T.ink v = x ∧ (∀ a ∈ S.W.flatten, T.ink a = S.ink a) ∧
      u ∉ S.W.flatten ∧ v ∉ S.W.flatten ∧ u≠v := by
  obtain ⟨v,hv⟩ := fresh_slot S.W.flatten
  obtain ⟨u,hu'⟩ := fresh_slot (v::S.W.flatten)
  have ⟨huv,hu⟩ := not_or.mp (mt List.mem_cons.mpr hu')
  obtain ⟨V,hV,eV,_⟩ := S.pad_front _ P hw v hv
  let R := V.rotated (v::A) B P hV
  have hr : R.W = (B++v::A)::P := rfl
  have hru : u ∉ R.W.flatten := by
    rw [hr]
    simp only [hw,List.flatten_cons,List.mem_append,List.mem_cons,not_or] at hu ⊢
    exact ⟨⟨hu.1.2,huv,hu.1.1⟩,hu.2⟩
  obtain ⟨U,hU,eU,_⟩ := R.pad_front _ P hr u hru
  let W := (u::A)::(v::B)::P
  have cp : U.ps = S.ps := eU.trans eV
  have p : W.flatten.Perm (u::v::S.W.flatten) := by
    simp only [W,hw,List.flatten_cons,List.cons_append,List.append_assoc]
    exact List.perm_middle.cons _
  have hx : ∀ a ∈ A++B, ForestReach W ((u,v)::S.ps) a u := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact mem_hub (U:=A) List.mem_cons_self _ (List.mem_cons_of_mem _ ha)
    · exact .trans (mem_hub (U:=B) (List.mem_cons_of_mem _ List.mem_cons_self)
        _ (List.mem_cons_of_mem _ ha)) (.symm (.edge List.mem_cons_self))
  have con : SpanningExtraction.Connected W ((u,v)::S.ps) := by
    refine connect_extras p (.edge List.mem_cons_self) ?_ ?_
    · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (S.words (A++B)
        (by rw [hw]; exact List.mem_cons_self))
      exact ⟨a,by rw [hw]; exact List.mem_append_left _ ha,hx _ ha⟩
    · intro a ha b hb
      refine transport ?_ (fun _ h => .edge (List.mem_cons_of_mem _ h)) (S.conn _ ha _ hb)
      intro w hw' c hc d hd
      rw [hw] at hw'
      rcases List.mem_cons.mp hw' with rfl|hw'
      · exact .trans (hx _ hc) (.symm (hx _ hd))
      · exact .vertex ⟨w,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw'),hc,hd⟩
  have aw : (weave ((u,v)::S.ps) (faceArcs W)).Perm (faceArcs U.faces) := by
    rw [weave_cons_pair]
    have ur := U.arcs
    rw [hU,cp] at ur
    refine (weave_preserves_perm S.ps ?_).trans ur
    exact join_book u v A B P (by simpa [hw] using hu) (by simpa [hw] using hv)
  have eu : U.faces.length + W.length = S.ps.length + 3 := by
    have e := U.euler
    rw [hU,cp] at e
    simp only [W,List.length_cons] at e ⊢
    omega
  have words : ∀ w ∈ W, w≠[] := by
    intro w hw'
    rcases List.mem_cons.mp hw' with rfl|hw'
    · simp
    rcases List.mem_cons.mp hw' with rfl|hw'
    · simp
    exact S.words _ (by rw [hw]; exact List.mem_cons_of_mem _ hw')
  let T := S.add x u v hu hv huv W U.faces p words U.ne con aw eu
  refine ⟨T,u,v,rfl,rfl,?_,?_,?_,hu,hv,huv⟩
  · simp [T,Scene.add]
  · simp [T,Scene.add]
  · intro a ha
    simp [T,Scene.add,show a≠u from fun h => hu (h ▸ ha),show a≠v from fun h => hv (h ▸ ha)]

theorem split (x:Option E) (A B:List (Option E)) (P:Bag E) (h:Real ((A++B)::P)) :
    Real ((x::A)::(x::B)::P) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨w,V,hW,hw,rfl⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨T,u,v,ht,_,hu,hv,hk,_⟩ := S.split_raw x a b V hW
  have ha : a.map T.ink = a.map S.ink := List.map_congr_left (fun c hc =>
    hk c (by rw [hW]; exact List.mem_append_left _ (List.mem_append_left _ hc)))
  have hb : b.map T.ink = b.map S.ink := List.map_congr_left (fun c hc =>
    hk c (by rw [hW]; exact List.mem_append_left _ (List.mem_append_right _ hc)))
  have hvv : V.map (List.map T.ink) = V.map (List.map S.ink) :=
    maps_kept (fun c hc => hk c (by rw [hW]; exact List.mem_append_right _ hc))
  refine ⟨α,d,i,T,?_⟩
  simp [Scene.rows,ht,hu,hv,ha,hb,hvv]

theorem pad (w : List (Option E)) (P : Bag E) (h : Real (w::P)) :
    Real ((none::w)::P) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨W,V,hw,rfl,rfl⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨u,hu⟩ := fresh_slot S.W.flatten
  obtain ⟨T,ht,_,hc,hk⟩ := S.pad_front W V hw u hu
  have ha : W.map T.ink = W.map S.ink :=
    List.map_congr_left (fun c h => hk c (by rw [hw]; exact List.mem_append_left _ h))
  have hv : V.map (List.map T.ink) = V.map (List.map S.ink) :=
    maps_kept (fun c h => hk c (by rw [hw]; exact List.mem_append_right _ h))
  refine ⟨α,d,i,T,?_⟩
  simp [Scene.rows,ht,hc,ha,hv]

theorem detach (g : E) (U : List (Option E)) (P : Bag E)
    (h : Real ((some g::some g::U)::P)) :
    Real ((none::U)::turn (some g,none)::P) := by
  have h₁ := Real.rotate [some g] (some g::U) P h
  have h₂ := pad _ _ h₁
  have h₃ := Real.rotate (none::some g::U) [some g] P h₂
  have h₄ := split none [some g,none,some g] U P h₃
  have h₅ := Real.rotate [none] [some g,none,some g] _ h₄
  exact h₅.perm (.swap _ _ _)

end
end Kuratowski.Rotation.Painted
