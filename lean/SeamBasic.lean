import SeamScene

/-! Rotations of vertex words, and transport of connectivity under local surgery. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {α β E : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem transport {V W : FaceBook α} {ps qs : List (α×α)}
    (verts : ∀ w ∈ V, ∀ a ∈ w, ∀ b ∈ w, ForestReach W qs a b)
    (edges : ∀ p ∈ ps, ForestReach W qs p.1 p.2)
    {a b} (r : ForestReach V ps a b) : ForestReach W qs a b := by
  induction r with
  | refl a => exact .refl a
  | vertex h =>
    obtain ⟨w,hw,ha,hb⟩ := h
    exact verts w hw _ ha _ hb
  | edge h => exact edges _ h
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

def Scene.reword (S : Scene α E) (W : FaceBook α)
    (words : ∀ w ∈ W, w ≠ [])
    (card : S.W.length = W.length)
    (p : S.W.flatten.Perm W.flatten)
    (q : (faceArcs S.W).Perm (faceArcs W))
    (verts : ∀ w ∈ S.W, ∀ a ∈ w, ∀ b ∈ w, SameWord W a b) :
    Scene α E where
  W := W
  ps := S.ps
  ink := S.ink
  faces := S.faces
  clean := p.nodup S.clean
  words := words
  live := by
    intro he
    apply S.live
    exact List.length_eq_zero_iff.mp (by simpa [he] using card)
  fresh := S.fresh
  fit := by
    intro e he
    obtain ⟨ha,hb,hn⟩ := S.fit e he
    exact ⟨p.mem_iff.mp ha,p.mem_iff.mp hb,hn⟩
  conn := by
    intro a ha b hb
    exact transport (fun w hw c hc d hd => .vertex (verts w hw c hc d hd))
      (fun _ h => .edge h) (S.conn _ (p.mem_iff.mpr ha) _ (p.mem_iff.mpr hb))
  ne := S.ne
  arcs := (weave_preserves_perm S.ps q.symm).trans S.arcs
  euler := by rw [← card]; exact S.euler
  paired := S.paired
  covered := fun a ha => S.covered a (p.mem_iff.mpr ha)

def Scene.reorder (S : Scene α E) (W : FaceBook α) (p : S.W.Perm W) : Scene α E :=
  S.reword W (fun w hw => S.words w (p.mem_iff.mpr hw)) p.length_eq p.flatten
    (p.flatMap_right cycleArcs) (fun w hw _ ha _ hb => ⟨w,p.mem_iff.mp hw,ha,hb⟩)

omit [DecidableEq α] in
theorem pullback {X:List α} {Y:List β} (f:α→β) (h : (X.map f).Perm Y) :
    ∃ X', X.Perm X' ∧ X'.map f = Y := by
  induction Y generalizing X with
  | nil => exact ⟨X,.refl _,List.length_eq_zero_iff.mp h.length_eq⟩
  | cons y ys ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    obtain ⟨U,V,rfl⟩ := List.append_of_mem hx
    have p : (U ++ x :: V).Perm (x :: (U++V)) := List.perm_middle
    obtain ⟨Z,hZ,rfl⟩ := ih ((p.map f).symm.trans h |>.cons_inv)
    exact ⟨x::Z,p.trans (hZ.cons _),rfl⟩

theorem Real.strict {P:Bag E} (h : Real P) :
    ∃ (α:Type) (_:DecidableEq α) (_:Infinite α) (S:Scene α E), S.rows = P := by
  obtain ⟨α,d,i,S,r⟩ := h
  obtain ⟨W,p,hW⟩ := pullback (List.map S.ink) r
  exact ⟨α,d,i,S.reorder W p,hW⟩

def Scene.rotated (S : Scene α E) (A B : List α) (P : FaceBook α)
    (h : S.W = (A++B)::P) : Scene α E :=
  S.reword ((B++A)::P) (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · have hne := S.words _ (h ▸ List.mem_cons_self : A++B ∈ S.W)
      simpa [and_comm] using hne
    · exact S.words _ (by rw [h]; exact List.mem_cons_of_mem _ hw))
    (by rw [h]; rfl)
    (by rw [h,List.flatten_cons,List.flatten_cons]; exact List.perm_append_comm.append_right _)
    (by rw [h]; simp only [faceArcs,List.flatMap_cons]
        exact (cycleArcs_rotate A B).append_right _)
    (by
      intro w hw a ha b hb
      rw [h] at hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨B++A,List.mem_cons_self,List.perm_append_comm.mem_iff.mp ha,
          List.perm_append_comm.mem_iff.mp hb⟩
      · exact ⟨w,List.mem_cons_of_mem _ hw,ha,hb⟩)

theorem Real.rotate (A B:List (Option E)) (P:Bag E) (h:Real ((A++B)::P)) :
    Real ((B++A)::P) := by
  obtain ⟨α,d,i,S,r⟩ := h.strict
  obtain ⟨w,V,hW,hw,rfl⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hw
  refine ⟨α,d,i,S.rotated a b V hW,?_⟩
  change ((b++a).map S.ink :: V.map (List.map S.ink)).Perm _
  rw [List.map_append]

end
end Kuratowski.Rotation.Painted
