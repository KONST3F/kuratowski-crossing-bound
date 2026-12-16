import ResumeGeometryLetters

/-! Full census and alternating words at the old crossing and each
crossed window. A ghost side or a padded track has colour none. -/
namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Rotation NativeLanes LaneSubdivision Sweep Mode
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
attribute [local instance] Mode.eqEdge
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] (P : Plan G F k)
variable (n : P.M.Segment → ℕ)

theorem split_census {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) (f : γ → δ) :
    (Finset.univ.toList.map f).Perm
      (Finset.univ.toList.map (fun x => f (e (.inl x))) ++
       Finset.univ.toList.map (fun y => f (e (.inr y)))) := by
  let l := (Finset.univ.toList.map (@Sum.inl α β)) ++ (Finset.univ.toList.map (@Sum.inr α β))
  have hl : l.Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective,?_⟩
    intro a ha b hb he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    cases he
  have H : Finset.univ.toList.Perm (l.map e) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (hl.map e.injective)).mpr
    intro a
    refine ⟨fun _ => ?_,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩
    obtain ⟨x,rfl⟩ := e.surjective a
    apply List.mem_map_of_mem
    cases x <;> simp [l]
  simpa only [l,List.map_map,List.map_append,Function.comp_def] using H.map f

def citizens : List (On P.D) :=
  letI : Fintype (On P.D) := Fintype.ofFinite _
  Finset.univ.toList

def register : List (P.Joint n) := Finset.univ.toList

theorem citizens_all (v : On P.D) : v ∈ P.citizens := by simp [citizens]
theorem register_all (j : P.Joint n) : j ∈ P.register n := by simp [register]

theorem segment_base (s : P.M.Segment) {e : F} (h : P.segmentInk s = some e) : P.OnBase e := by
  apply (P.role_iff e).mp
  rcases s with i|b|j
  · exact ⟨.inl ⟨i,P.M.payIndex P.D i⟩,h⟩
  · exact ⟨.inl ⟨diagonals k b,P.M.payIndex P.D (diagonals k b)⟩,h⟩
  · exact ⟨.inr j,h⟩

namespace Seating
variable {P} (A : P.Seating)

abbrev house (v : On P.D) := A.portfolio n (.inl v)
abbrev joint (j : P.Joint n) := A.portfolio n (.inr j)

theorem households :
    (A.leaves n).Perm (P.citizens.map (A.house n) ++ (P.register n).map (A.joint n)) := by
  let : Fintype (On P.D) := Fintype.ofFinite _
  rw [leaves,Scatter.book,DartRotation.initial,List.map_map]
  exact split_census (P.beds n) ((A.posts n).turn.word ∘ P.peakWord n)

variable (W : P.M.Window n → Option F)

theorem centre_tenants :
    let a := some (P.tollEdge (diagonals k false))
    let b := some (P.tollEdge (diagonals k true))
    (A.joint n (.inl ())).map (P.letterInk n W) = [a,b,a,b] := by
  have empty (d) (hd : d ∈ P.peakWord n (.inl (.inr ()))) :
      (A.posts n).turn.bucket d = [] := by
    apply Scatter.bucket_none
    intro s he
    apply A.at_centre n s
    exact (congrArg (dartVertex (P.M.ground (P.thickness n))) he).trans
      (((P.M.socket P.D n).contents _ _).mp hd)
  have he (l : List (P.edgeEnd n)) (hl : ∀ d ∈ l, (A.posts n).turn.bucket d = []) :
      ((A.posts n).turn.word l).map (P.letterInk n W) = l.map (P.ink n) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Scatter.word,List.flatMap_cons,Scatter.atom,hl _ List.mem_cons_self,
        List.map_nil,List.singleton_append,List.map_cons,List.map_cons]
      rw [← Scatter.word,ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))]
      rfl
  exact (he _ empty).trans (P.centre_colours n)

theorem window_atom (x : P.Curtains n) (d : P.edgeEnd n) (h : P.shadePost n x = opposite d) :
    (A.posts n).turn.atom d = [Sum.inl d,Sum.inr (.inr x)] := by
  rw [Scatter.atom,Scatter.turn_bucket,←h]
  change _ :: ((A.posts n).bucket ((A.posts n).post (.inr x))).map _ = _
  rw [(A.posts n).bucket_unique _ (A.post_unique n x)]
  rfl

theorem window_tenants (j : P.M.Window n) :
    (A.joint n (.inr j)).map (P.letterInk n W) =
      [P.segmentInk j.1,W j,P.segmentInk j.1,W j] := by
  rcases j with ⟨s,j⟩
  change ((A.posts n).turn.word ((P.M.socket P.D n).word (P.M.tagPass P.D n s j))).map _ = _
  rw [P.M.socket_pass,Scatter.word,List.flatMap_cons,List.flatMap_singleton,
    A.window_atom n (⟨s,j⟩,false) _ (P.M.along_false _ _ _ _),
    A.window_atom n (⟨s,j⟩,true) _ (P.M.along_true _ _ _ _)]
  have he := P.pass_colours n s j
  change [P.ink n _,P.ink n _] = [_,_] at he
  obtain ⟨h₁,h₂⟩ := List.cons.inj he
  change [P.ink n _,W ⟨s,j⟩,P.ink n _,W ⟨s,j⟩] = _
  exact congrArg₂ (fun a b => [a,W ⟨s,j⟩,b,W ⟨s,j⟩]) h₁ (List.singleton_inj.mp h₂)

theorem alternation (hoff : ∀ j e, W j = some e → ¬P.OnBase e)
    (j : P.Joint n) : Alternating F (P.letterInk n W) (A.joint n j) := by
  rcases j with ⟨⟩|w
  · refine ⟨_,_,A.centre_tenants n W,fun e h g => diagonals_ne k ?_⟩
    exact P.toll_injective (Option.some.inj (h.trans g.symm))
  · exact ⟨_,_,A.window_tenants n W w,fun e h g => hoff w e g (P.segment_base _ h)⟩

end Seating
end
end Kuratowski.OnePart.Plan
#print axioms Kuratowski.OnePart.Plan.Seating.households
#print axioms Kuratowski.OnePart.Plan.Seating.alternation
