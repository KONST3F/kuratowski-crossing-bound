import SeamBasic

/-! A free slot at a prescribed vertex. The colour of every old slot is
preserved. The inserted slot subdivides a single facial successor. -/
namespace Kuratowski.Rotation.Painted
open Classical RoomSplice
noncomputable section

variable {α E : Type}

theorem maps_kept {f g : α → Option E} {W : FaceBook α}
    (h : ∀ a ∈ W.flatten, f a = g a) : W.map (List.map f) = W.map (List.map g) :=
  List.map_congr_left (fun w hw => List.map_congr_left (fun a ha =>
    h a (List.mem_flatten.mpr ⟨w,hw,ha⟩)))

theorem expand_static (add : α → List α) (w : List α)
    (h : ∀ x ∈ w, add x = []) : expandWord add w = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [expandWord,List.flatMap_cons,h x List.mem_cons_self,List.cons_append,
      List.nil_append]
    exact congrArg (List.cons x) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

variable [DecidableEq α]

theorem Scene.ps_in (S : Scene α E) {a : α} (ha : a ∈ pairedDarts S.ps) :
    a ∈ S.W.flatten := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨hl,hr,_⟩ := S.fit p hp
  rcases List.mem_cons.mp h with rfl|h
  · exact hl
  · rw [List.mem_singleton.mp h]; exact hr

theorem Scene.pad_front (S : Scene α E) (w : List α) (P : FaceBook α)
    (hw : S.W = w::P) (u : α) (hu : u ∉ S.W.flatten) :
    ∃ T : Scene α E, T.W = (u::w)::P ∧ T.ps = S.ps ∧ T.ink u = none ∧
      ∀ a ∈ S.W.flatten, T.ink a = S.ink a := by
  have hwne := S.words w (by rw [hw]; exact List.mem_cons_self)
  obtain ⟨R,x,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left hwne
  let W := (u::(R++[x]))::P
  let col := fun y => if y=u then none else S.ink y
  let add := fun y => if treeMate S.ps y = x then [u] else []
  have hW : W.flatten = u :: S.W.flatten := by simp [W,hw]
  have hcol : ∀ a ∈ S.W.flatten, col a = S.ink a := by
    intro a ha
    simp [col,show a ≠ u from fun h => hu (h ▸ ha)]
  have nx : (x :: (R ++ P.flatten)).Nodup := by
    have d := S.clean
    rw [hw,List.flatten_cons,List.append_assoc,List.singleton_append] at d
    exact List.perm_middle.nodup d
  have nr : x ∉ R ∧ x ∉ P.flatten := by
    simpa only [List.mem_append,not_or] using (List.nodup_cons.mp nx).1
  have stat : ∀ (v:List α), x ∉ v → expandWord (add ∘ treeMate S.ps) v = v := by
    intro v hv
    refine expand_static _ _ ?_
    intro z hz
    simp [add,treeMate_involutive S.fresh z,show z ≠ x from fun h => hv (h ▸ hz)]
  have he : expandBook (add ∘ treeMate S.ps) S.W = ((R++[x])++[u])::P := by
    have hp : expandBook (add ∘ treeMate S.ps) P = P := by
      exact (List.map_congr_left (g:=id) (fun v hv => stat v
        (fun hx => nr.2 (List.mem_flatten.mpr ⟨v,hv,hx⟩)))).trans (List.map_id P)
    have hR := stat R nr.1
    have hx : add (treeMate S.ps x) = [u] := by simp [add,treeMate_involutive S.fresh x]
    rw [hw]
    change expandWord _ (R++[x]) :: expandBook _ P = _
    rw [hp]
    unfold expandWord at hR ⊢
    rw [List.flatMap_append,hR]
    simp [hx]
  have arcs : (weave S.ps (faceArcs W)).Perm (faceArcs (expandBook add S.faces)) := by
    have hh := RoomSeams.insert_inactive_sectors S.W S.faces S.ps add (by
      intro a y hy
      have hyu : y=u := by
        unfold add at hy
        split at hy
        · exact List.mem_singleton.mp hy
        · contradiction
      subst y; exact fun h => hu (S.ps_in h)) S.arcs
    rw [he] at hh
    refine (weave_preserves_perm S.ps ?_).trans hh
    change (cycleArcs ([u]++(R++[x])) ++ faceArcs P).Perm
      (cycleArcs ((R++[x])++[u]) ++ faceArcs P)
    exact (cycleArcs_rotate _ _).append_right _
  have hx : x ∈ S.W.flatten := by simp [hw]
  have reach : ∀ a ∈ S.W.flatten, ∀ b ∈ S.W.flatten, ForestReach W S.ps a b := by
    intro a ha b hb
    refine transport ?_ (fun _ h => .edge h) (S.conn _ ha _ hb)
    intro v hv c hc d hd
    rw [hw] at hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact .vertex ⟨_,List.mem_cons_self,List.mem_cons_of_mem _ hc,List.mem_cons_of_mem _ hd⟩
    · exact .vertex ⟨v,List.mem_cons_of_mem _ hv,hc,hd⟩
  have reachX : ∀ a ∈ W.flatten, ForestReach W S.ps a x := by
    intro a ha
    rw [hW] at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .vertex ⟨_,List.mem_cons_self,List.mem_cons_self,by simp⟩
    · exact reach _ ha _ hx
  have eul := S.euler
  rw [hw] at eul
  refine ⟨{
      W := W, ps := S.ps, ink := col, faces := expandBook add S.faces,
      clean := by rw [hW]; exact List.nodup_cons.mpr ⟨hu,S.clean⟩
      words := ?_, live := by simp [W], fresh := S.fresh
      fit := ?_, conn := fun a ha b hb => .trans (reachX a ha) (.symm (reachX b hb))
      ne := ?_, arcs := arcs, euler := by simpa [expandBook,W] using eul
      paired := ?_, covered := ?_},rfl,rfl,by simp [col],hcol⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · simp
    · exact S.words v (by rw [hw]; exact List.mem_cons_of_mem _ hv)
  · intro p hp
    obtain ⟨a,b,c⟩ := S.fit p hp
    rw [hW]
    exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (S.ne _ hv)
    have h : a ∈ expandWord add v := (mem_expandWord _ _ _).mpr ⟨a,ha,Or.inl rfl⟩
    exact fun r => List.not_mem_nil (r ▸ h)
  · intro p hp
    obtain ⟨a,b,_⟩ := S.fit p hp
    rw [hcol _ a,hcol _ b]; exact S.paired _ hp
  · intro a ha hc
    rw [hW] at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [col] at hc
    · exact S.covered a ha ((hcol _ ha) ▸ hc)

end
end Kuratowski.Rotation.Painted
