import SeamSplit

/-! Removal of temporary loops. Isolating one endpoint, followed by
rotation back to its exact position, inserts a bend and never changes
the order of colours in any old vertex. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {α E : Type} [DecidableEq α]

theorem Scene.subdivide [Infinite α] (S : Scene α E) (e : α×α) (he : e ∈ S.ps) :
    ∃ (T : Scene α E) (x : Option E), T.rows.Perm (bend x::S.rows) ∧
      ∀ p ∈ T.ps, SameWord T.W p.1 p.2 → p ∈ S.ps ∧ SameWord S.W p.1 p.2 ∧ p ≠ e := by
  obtain ⟨a,b⟩ := e
  have ha : a ∈ S.W.flatten := (S.fit _ he).1
  obtain ⟨w,hw,hwa⟩ := List.mem_flatten.mp ha
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hwa
  obtain ⟨I,J,hij⟩ := List.append_of_mem hw
  let P := I++J
  let x := S.ink a
  have pm : S.W.Perm ((L++a::R)::P) := by rw [hij]; exact List.perm_middle
  have pk : S.W.flatten.Perm (a::(L++R++P.flatten)) := by
    refine pm.flatten.trans ?_
    simp only [List.flatten_cons,List.append_assoc,List.cons_append]
    exact List.perm_middle
  have na := (pk.nodup S.clean).notMem
  let U := S.reorder _ pm
  let V := U.rotated L (a::R) P rfl
  have vm : S.W.flatten.Perm V.W.flatten := by
    refine pm.flatten.trans ?_
    change (List.flatten ((L++a::R)::P)).Perm (List.flatten (((a::R)++L)::P))
    rw [List.flatten_cons,List.flatten_cons]
    exact List.perm_append_comm.append_right _
  obtain ⟨Y,u,v,hy,ey,hu,hv,keep,nu,nv,uv⟩ :=
    V.split_raw x [a] (R++L) P rfl
  let Z := Y.reorder ((v::(R++L))::[u,a]::P) (by rw [hy]; exact .swap _ _ _)
  let T := Z.rotated (v::R) L ([u,a]::P) rfl
  have wt : T.W = (L++v::R)::[u,a]::P := rfl
  have et : T.ps = (u,v)::S.ps := ey
  have ku : T.ink u = x := hu
  have kv : T.ink v = x := hv
  have kept : ∀ c ∈ S.W.flatten, T.ink c = S.ink c :=
    fun c hc => keep c (vm.mem_iff.mp hc)
  have old : ∀ c ∈ S.W.flatten, c≠u ∧ c≠v := fun c h =>
    ⟨fun p => nu (vm.mem_iff.mp (p ▸ h)),fun p => nv (vm.mem_iff.mp (p ▸ h))⟩
  have naL : a ∉ L := fun m => na (List.mem_append_left _ (List.mem_append_left _ m))
  have naR : a ∉ R := fun m => na (List.mem_append_left _ (List.mem_append_right _ m))
  have naP : a ∉ P.flatten := fun m => na (List.mem_append_right _ m)
  have hL : L.map T.ink = L.map S.ink := List.map_congr_left fun c h =>
    kept c (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ h))))
  have hR : R.map T.ink = R.map S.ink := List.map_congr_left fun c h =>
    kept c (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ h))))
  have hP : P.map (List.map T.ink) = P.map (List.map S.ink) := maps_kept fun c h =>
    kept c (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  have ka : T.ink a = x := kept _ ha
  have nuL : u ∉ L := fun h =>
    (old u (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ h))))).1 rfl
  have nuR : u ∉ R := fun h =>
    (old u (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ h))))).1 rfl
  have nuP : u ∉ P.flatten := fun h =>
    (old u (pk.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ h)))).1 rfl
  have first : L++a::R ∈ S.W := pm.mem_iff.mpr List.mem_cons_self
  refine ⟨T,x,?_,?_⟩
  · have pr : S.rows.Perm ((L++a::R).map S.ink :: P.map (List.map S.ink)) :=
      pm.map (List.map S.ink)
    refine List.Perm.trans ?_ (pr.symm.cons _)
    simp only [Scene.rows,wt,List.map_cons,List.map_append,List.map_nil,hL,hR,hP,ka,ku,kv]
    exact .swap _ _ _
  · intro p hp hloop
    rw [wt] at hloop
    rw [et] at hp
    obtain ⟨w,hw,hl,hr⟩ := hloop
    rcases List.mem_cons.mp hp with rfl|hp
    · change u ∈ w at hl
      change v ∈ w at hr
      rcases List.mem_cons.mp hw with rfl|hw
      · simp [nuL,nuR,uv] at hl
      rcases List.mem_cons.mp hw with rfl|hw
      · simp [Ne.symm uv,Ne.symm (old a ha).2] at hr
      exact False.elim (nuP (List.mem_flatten.mpr ⟨w,hw,hl⟩))
    obtain ⟨h₁,h₂,hn⟩ := S.fit _ hp
    have ⟨n₁u,n₁v⟩ := old _ h₁
    have ⟨n₂u,n₂v⟩ := old _ h₂
    refine ⟨hp,?_⟩
    rcases List.mem_cons.mp hw with rfl|hw
    · have hlt : p.1 ∈ L++a::R := by simp at hl ⊢; tauto
      have hrt : p.2 ∈ L++a::R := by simp at hr ⊢; tauto
      refine ⟨⟨_,first,hlt,hrt⟩,?_⟩
      intro pe; subst p
      simp [naL,naR,(old a ha).2] at hl
    rcases List.mem_cons.mp hw with rfl|hw
    · have la : p.1 = a := by simpa [n₁u] using hl
      have ra : p.2 = a := by simpa [n₂u] using hr
      exact False.elim (hn (la.trans ra.symm))
    refine ⟨⟨w,pm.mem_iff.mpr (List.mem_cons_of_mem _ hw),hl,hr⟩,?_⟩
    intro pe; subst p
    exact naP (List.mem_flatten.mpr ⟨w,hw,hl⟩)

theorem Scene.deloop_aux [Infinite α] (S : Scene α E) (L : List (α×α))
    (cover : ∀ p ∈ S.ps, SameWord S.W p.1 p.2 → p ∈ L) :
    ∃ (T : Scene α E) (bs : List (Option E)), T.NoLoops ∧
      T.rows.Perm (S.rows ++ bs.map bend) := by
  induction L generalizing S with
  | nil =>
    refine ⟨S,[],?_,by simp⟩
    exact fun p hp _ hs => List.not_mem_nil (cover p hp hs)
  | cons e L ih =>
    by_cases he : e ∈ S.ps
    · obtain ⟨U,x,hU,hk⟩ := S.subdivide e he
      obtain ⟨T,bs,hn,ht⟩ := ih U (by
        intro p hp hs
        obtain ⟨hm,hw,hn⟩ := hk _ hp hs
        exact (List.mem_cons.mp (cover p hm hw)).resolve_left hn)
      refine ⟨T,x::bs,hn,ht.trans ((hU.append_right _).trans ?_)⟩
      exact List.perm_middle.symm
    · exact ih S (fun p hp hs =>
        (List.mem_cons.mp (cover p hp hs)).resolve_left (fun q => he (q ▸ hp)))

theorem deloop (P:Bag E) (h:Real P) :
    ∃ α:Type, ∃ _ : DecidableEq α, ∃ S:Scene α E, ∃ bs: List (Option E),
      S.NoLoops ∧ S.rows.Perm (P++bs.map bend) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨T,bs,hn,ht⟩ := S.deloop_aux S.ps (fun _ hp _ => hp)
  exact ⟨α,d,T,bs,hn,by rw [← r]; exact ht⟩

end
end Kuratowski.Rotation.Painted
