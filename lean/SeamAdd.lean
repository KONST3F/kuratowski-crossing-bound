import SeamPad

/-! Adding one fresh ribbon to a painted spherical book. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section

variable {α E : Type}

theorem mem_hub {W : FaceBook α} {ps : List (α×α)} {x : α} {U : List α}
    (hu : x::U ∈ W) (a : α) (ha : a ∈ x::U) : ForestReach W ps a x :=
  .vertex ⟨_,hu,ha,List.mem_cons_self⟩

theorem connect_extras {W : FaceBook α} {ps : List (α×α)} {u v : α} {L : List α}
    (p : W.flatten.Perm (u::v::L))
    (uv : ForestReach W ps u v)
    (touch : ∃ a ∈ L, ForestReach W ps a u)
    (base : ∀ a ∈ L, ∀ b ∈ L, ForestReach W ps a b) :
    SpanningExtraction.Connected W ps := by
  obtain ⟨x,hx,c⟩ := touch
  have hh : ∀ a ∈ W.flatten, ForestReach W ps a u := by
    intro a ha
    rcases List.mem_cons.mp (p.mem_iff.mp ha) with rfl|ha
    · exact .refl _
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .symm uv
    · exact .trans (base a ha x hx) c
  exact fun a ha b hb => .trans (hh a ha) (.symm (hh b hb))

variable [DecidableEq α]

def Scene.add (S : Scene α E) (x : Option E) (u v : α)
    (hu : u ∉ S.W.flatten) (hv : v ∉ S.W.flatten) (huv : u≠v)
    (W F : FaceBook α)
    (p : W.flatten.Perm (u::v::S.W.flatten))
    (words : ∀ w ∈ W, w ≠ [])
    (ne : ∀ w ∈ F, w ≠ [])
    (conn : SpanningExtraction.Connected W ((u,v)::S.ps))
    (arcs : (weave ((u,v)::S.ps) (faceArcs W)).Perm (faceArcs F))
    (eul : F.length + W.length = S.ps.length + 3) :
    Scene α E :=
  let ink := fun y => if y=u ∨ y=v then x else S.ink y
  have kept : ∀ a ∈ S.W.flatten, ink a = S.ink a := by
    intro a ha
    simp [ink,show a≠u from fun h => hu (h ▸ ha),show a≠v from fun h => hv (h ▸ ha)]
  {
    W := W
    ps := (u,v)::S.ps
    ink := ink
    faces := F
    clean := by
      exact p.symm.nodup (List.nodup_cons.mpr ⟨by simp [huv,hu],List.nodup_cons.mpr ⟨hv,S.clean⟩⟩)
    words := words
    live := by
      have hh := p.mem_iff.mpr List.mem_cons_self
      intro q; simp [q] at hh
    fresh := by
      change (u::v::pairedDarts S.ps).Nodup
      exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim huv
        (fun m => hu (S.ps_in m)),List.nodup_cons.mpr ⟨fun h => hv (S.ps_in h),S.fresh⟩⟩
    fit := by
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨p.mem_iff.mpr List.mem_cons_self,
          p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),huv⟩
      · obtain ⟨a,b,c⟩ := S.fit e he
        exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)),
          p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)),c⟩
    conn := conn
    ne := ne
    arcs := arcs
    euler := by simpa [Nat.add_assoc] using eul
    paired := by
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · simp [ink]
      · obtain ⟨a,b,_⟩ := S.fit e he
        rw [kept _ a,kept _ b]; exact S.paired _ he
    covered := by
      intro a ha hc
      change a ∈ u::v::pairedDarts S.ps
      rcases List.mem_cons.mp (p.mem_iff.mp ha) with rfl|ha
      · exact List.mem_cons_self
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_cons.mp ha with rfl|ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (S.covered _ ha ((kept _ ha) ▸ hc))
  }

theorem join_book (u v : α) (A B : List α) (P : FaceBook α)
    (hu : u ∉ (A++B++P.flatten)) (hv : v ∉ (A++B++P.flatten)) :
    ((faceArcs ((u::A)::(v::B)::P)).map (mapSource (swapDart u v))).Perm
      (faceArcs ((u::(B++v::A))::P)) := by
  have avoid : ∀ a ∈ A++B++P.flatten, a ≠ u ∧ a ≠ v :=
    fun a ha => ⟨fun e => hu (e ▸ ha),fun e => hv (e ▸ ha)⟩
  have ha : avoids u v A := fun a h =>
    avoid a (List.mem_append_left _ (List.mem_append_left _ h))
  have hb : avoids u v B := fun a h =>
    avoid a (List.mem_append_left _ (List.mem_append_right _ h))
  have hp : ∀ w ∈ P, avoids u v w := fun w hw a h =>
    avoid a (List.mem_append_right _ (List.mem_flatten.mpr ⟨w,hw,h⟩))
  change ((faceArcs ([(u::A),(v::B)]++P)).map _).Perm
    (cycleArcs (u::(B++v::A)) ++ faceArcs P)
  have hk : faceArcs ([u::A,v::B]++P) = faceArcs [u::A,v::B] ++ faceArcs P :=
    List.flatMap_append
  rw [hk,List.map_append,swap_faceArcs_unchanged _ _ _ hp]
  exact (join_faces _ _ _ _ ha hb).append_right _

end
end Kuratowski.Rotation.Painted
