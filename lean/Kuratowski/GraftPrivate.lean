import Kuratowski.GraftIntervals
import Kuratowski.MarkedBudget

/-! Any crossing involving an untraced edge spends a local protected
pair. Two immediate returns with the same core end are nested, not
alternating, so no same-terminal request is needed. -/
namespace Kuratowski.OnePart.Plan.Mounted
open Classical CoreBridges Omega FrameAdapter Trace Protected Requests PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep RouteCatalogue Lanes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {V E : Type} {G : Graph V E} {k : Kind} {F : Finset E}
variable [Fintype V] [LinearOrder V] {P : Plan G F k} (M : P.Mounted)

private theorem inside_off {C : P.Com} (e : InsideE P.D F C) {x : V} (hx : OnCore P.D x)
    (h : G.Incident e.val.val x) : False := by
  rcases h with h | h
  · exact e.property.1.choose (h.symm ▸ hx)
  · exact e.property.2.choose (h.symm ▸ hx)

private theorem foot_core {C : P.Com} (l : Foot P.D F C) {x : V} (hx : OnCore P.D x)
    (h : G.Incident l.edge.val x) : l.label.val=x := by
  have hn : l.inner.val ≠ x := fun he => l.inner.property (he.symm ▸ hx)
  rcases l.joins with hf|hf <;> unfold Graph.Incident at h <;> rw [hf] at h
  · exact h.resolve_left hn
  · exact h.resolve_right hn

private def supported (C : P.Com) {i : ℕ} (v : P.RoomJob i) :=
  Exposed P.D F C (P.tree C) (P.a C) (P.jobEdge i v).val ∧
   ((∀ x, OnCore P.D x → G.Incident (P.jobEdge i v).val x → x ≠ (P.a C).label.val) ∨
    ∃ (l : P.Return C) (h : i=P.privateRoom (.inr ⟨C,l⟩)), v=.inr ⟨.inr ⟨C,l⟩,h⟩)

private theorem supports_here (C : P.Com) (st : P.Lanes) {i : ℕ} (v : P.RoomJob i) (b : Bool)
    (h : P.footPrint (P.tipSocket (P.roomTip st i v b))=.inl (.inl C) ∨
      ∃ l : P.Return C, P.footPrint (P.tipSocket (P.roomTip st i v b))=.inl (closed l)) :
    supported C v := by
  rcases v with ⟨t,ht⟩|⟨⟨D,e⟩|⟨D,t⟩,hv⟩
  · change P.footPrint (P.tipSocket (.inl (P.key st i t b)))=_ ∨
      ∃ l : P.Return C, P.footPrint (P.tipSocket (.inl (P.key st i t b)))=.inl (closed l) at h
    unfold key at h
    cases hn : neighbour (P.route t) i b with
    | some s =>
      rw [hn] at h
      simp only [tipSocket,footPrint,socketToGap,reduceCtorEq,exists_false,or_self] at h
    | none =>
      rw [hn] at h
      rcases t with ⟨D,l⟩|e <;> cases b <;>
        simp only [tipSocket,footPrint,socketToGap,closed,Sum.inl.injEq,Sum.inr.injEq,
          reduceCtorEq,exists_false,or_false,or_self] at h
      subst D
      refine ⟨⟨.inr l.val,rfl⟩,.inl ?_⟩
      intro x hx hxe he
      exact l.property ((foot_core (P:=P) l.val.val hx hxe).trans he)
  · change (.inl (.inl D) : P.Gap P.Widths)=_ ∨
      ∃ l : P.Return C, (.inl (.inl D) : P.Gap P.Widths)=.inl (closed l) at h
    simp only [closed,Sum.inl.injEq,reduceCtorEq,exists_false,or_false] at h
    subst D
    exact ⟨⟨.inl e,rfl⟩,.inl (fun _ hx hxe _ => inside_off (P:=P) e.val hx hxe)⟩
  · have eq : D=C := by
      cases b
      · simp only [roomTip,tipSocket,footPrint,closed,Sum.inl.injEq,reduceCtorEq,
          exists_false,or_false] at h
        exact h
      · obtain ⟨l,hl⟩ := h.resolve_left (by intro ht; cases ht)
        exact congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hl))))
    subst D
    exact ⟨⟨.inr t.val,rfl⟩,.inr ⟨t,hv,rfl⟩⟩

private theorem room_hit (st : P.Lanes) {i : ℕ} (v : P.RoomJob i) (b : Bool) :
    M.keyRoom (P.tipSocket (P.roomTip st i v b))=i := by
  apply M.only_here
  rcases v with ⟨t,ht⟩|⟨p,hp⟩
  · exact M.address.placed st ht b
  · subst i; exact M.private_in p b

private theorem interior_end (st : P.Lanes) {i : ℕ} (v : P.RoomJob i) {a b : ℕ}
    (h : alternate a b (P.nativeRank (M.words i) (M.Q.roomEnd P st i (v,false)))
       (P.nativeRank (M.words i) (M.Q.roomEnd P st i (v,true)))) :
    ∃ d : Bool, RouteCatalogue.inside a b (M.rankOf i (P.tipSocket (P.roomTip st i v d))) := by
  rcases h with h|h
  · exact ⟨false,h.1⟩
  · exact ⟨true,h.2⟩

theorem private_internal (hr : M.U.Returns) (st : P.Lanes) (i : ℕ) (u : P.PrivateJob)
    (h : i=P.privateRoom u) (v : P.RoomJob i) (hd : P.privateEdge u ≠ P.jobEdge i v)
    (ha : alternate (P.nativeRank (M.words i) (M.Q.roomEnd P st i (.inr ⟨u,h⟩,false)))
      (P.nativeRank (M.words i) (M.Q.roomEnd P st i (.inr ⟨u,h⟩,true)))
      (P.nativeRank (M.words i) (M.Q.roomEnd P st i (v,false)))
      (P.nativeRank (M.words i) (M.Q.roomEnd P st i (v,true)))) :
    P.internal {(P.privateEdge u).val,(P.jobEdge i v).val} := by
  have ne : (P.privateEdge u).val ≠ (P.jobEdge i v).val := fun e => hd (Subtype.ext e)
  obtain ⟨b,hb⟩ := M.interior_end st v ha
  have hz := M.room_hit st v b
  rcases u with ⟨C,e⟩|⟨C,l⟩
  · have hi : M.U.seats (.inl C)=i := by rw [M.hs]; exact h.symm
    let x := P.tipSocket (.inr (.inl ⟨C,e⟩,false))
    let y := P.tipSocket (.inr (.inl ⟨C,e⟩,true))
    have hh := M.root_between (x:=x) (y:=y) (C:=C) hi hz hi rfl rfl hb
    have H := supports_here C st v b (.inl hh)
    refine ⟨⟨C,⟨_,?_⟩⟩,rfl⟩
    exact ⟨_,_,rfl,ne,⟨.inl e,rfl⟩,H.1,fun x hx he _ => inside_off (P:=P) e.val hx he⟩
  · have hi : M.U.seats (.inl C)=i := by rw [M.hs]; exact h.symm
    have hh := M.return_between hr l hi hz hb
    obtain ⟨ex,hv|⟨t,ht,rfl⟩⟩ := supports_here C st v b hh
    · refine ⟨⟨C,⟨_,?_⟩⟩,rfl⟩
      refine ⟨_,_,rfl,ne,⟨.inr l.val,rfl⟩,ex,?_⟩
      intro x hx he he'
      exact hv x hx he' ((foot_core (P:=P) l.val.val hx he).symm.trans l.property)
    · exact (M.return_clear hr l t hi ha).elim

end
end Kuratowski.OnePart.Plan.Mounted
#print axioms Kuratowski.OnePart.Plan.Mounted.private_internal
