import GraftSocketKeys

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
open Rotation.Sweep
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α : Type} [DecidableEq α]

abbrev RoomJob (r : ℕ) := {t : P.Thread // r ∈ P.route t} ⊕ {j : P.PrivateJob // r = P.privateRoom j}

def roomTip (st : P.Lanes) (r : ℕ) (u : P.RoomJob r) (b : Bool) : P.Tip :=
  match u with
  | .inl t => .inl (P.key st r t.val b)
  | .inr p => .inr (p.val,b)

theorem roomTip_inj (st : P.Lanes) (r : ℕ) :
    Function.Injective (fun x : P.RoomJob r × Bool => P.roomTip st r x.1 x.2) := by
  rintro ⟨t,b⟩ ⟨u,c⟩ h
  rcases t with t|t <;> rcases u with u|u
  · have H := Sum.inl.inj h
    obtain ⟨hp,hq⟩ := P.key_injective st t.property u.property H
    exact Prod.ext (congrArg Sum.inl (Subtype.ext hp)) hq
  · cases h
  · cases h
  · have H := Sum.inr.inj h
    change (t.val,b) = (u.val,c) at H
    exact Prod.ext (congrArg Sum.inr (Subtype.ext (congrArg Prod.fst H))) (congrArg (Prod.snd (α:=P.PrivateJob)) H)

def Ground.roomEnd (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes)
    (r : ℕ) (x : P.RoomJob r × Bool) : P.GraftDart α :=
  Q.allSlots P (P.tipSocket (P.roomTip st r x.1 x.2))

theorem Ground.roomEnd_inj (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ) :
    Function.Injective (Q.roomEnd P st r) :=
  (Q.allSlots P).injective.comp (P.tipSocket_inj.comp (P.roomTip_inj st r))

variable [Fintype E]

private def roomList (r : ℕ) : List (P.RoomJob r) :=
  letI : Fintype P.Thread := Fintype.ofEquiv (Fin P.width) P.threadEquiv.symm
  letI : Fintype P.Com := Fintype.ofFinite _
  letI : ∀ C, Fintype (InsideE P.D F C) := fun _ => Fintype.ofFinite _
  letI : ∀ C, Fintype (Foot P.D F C) := fun C => feetFintype P.D F C
  letI : Fintype P.InsideJob := inferInstance
  letI : Fintype P.ReturnJob := inferInstance
  letI : Fintype P.PrivateJob := inferInstance
  (Finset.univ : Finset (P.RoomJob r)).toList

theorem roomList_complete (r : ℕ) (x : P.RoomJob r) : x ∈ P.roomList r := by
  simp [roomList]

theorem roomList_clean (r : ℕ) : (P.roomList r).Nodup := Finset.nodup_toList _

def Ground.jobs (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ) :
    List (P.GraftDart α × P.GraftDart α) :=
  (P.roomList r).map (fun x => (Q.roomEnd P st r (x,false),Q.roomEnd P st r (x,true)))

theorem Ground.jobs_iff (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (p : P.GraftDart α × P.GraftDart α) :
    p ∈ Q.jobs P st r ↔ ∃ x : P.RoomJob r,
      (Q.roomEnd P st r (x,false),Q.roomEnd P st r (x,true)) = p := by
  simp only [Ground.jobs,List.mem_map]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,P.roomList_complete r x,h⟩⟩

theorem Ground.used_iff (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (p : P.GraftDart α) :
    p ∈ pairedDarts (Q.jobs P st r) ↔ ∃ x : P.RoomJob r, ∃ b, Q.roomEnd P st r (x,b)=p := by
  constructor
  · intro h
    obtain ⟨pair,hp,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨x,rfl⟩ := (Q.jobs_iff P st r pair).mp hp
    rcases List.mem_cons.mp hm with hm|hm
    · exact ⟨x,false,hm.symm⟩
    · exact ⟨x,true,(List.mem_singleton.mp hm).symm⟩
  · rintro ⟨x,(_|_),rfl⟩
    · exact List.mem_flatMap.mpr ⟨_,(Q.jobs_iff P st r _).mpr ⟨x,rfl⟩,List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_,(Q.jobs_iff P st r _).mpr ⟨x,rfl⟩,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

theorem Ground.jobs_clean (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ) :
    (pairedDarts (Q.jobs P st r)).Nodup := by
  change (((P.roomList r).map (fun x => (Q.roomEnd P st r (x,false),Q.roomEnd P st r (x,true)))).flatMap
    (fun p => [p.1,p.2])).Nodup
  rw [List.flatMap_map,List.nodup_flatMap]
  constructor
  · intro x _
    have H := (Q.roomEnd_inj P st r).ne (by simp : (x,false) ≠ (x,true))
    simpa [Function.comp_def] using H
  · apply (P.roomList_clean r).imp
    intro x y he
    change List.Disjoint [Q.roomEnd P st r (x,false),Q.roomEnd P st r (x,true)]
      [Q.roomEnd P st r (y,false),Q.roomEnd P st r (y,true)]
    intro d hx hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      exact he (congrArg Prod.fst (Q.roomEnd_inj P st r (hx.symm.trans hy)))

def Ground.roomInput (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (u : List (P.GraftDart α)) (hn : u.Nodup) (hl : u≠[])
    (hp : ∀ x : P.RoomJob r, ∀ b, Q.roomEnd P st r (x,b) ∈ u) :
    Input (P.GraftDart α) where
  word := u
  pairs := Q.jobs P st r
  clean := hn
  nonempty := hl
  separate := Q.jobs_clean P st r
  valid p h := by
    obtain ⟨x,rfl⟩ := (Q.jobs_iff P st r p).mp h
    exact ⟨hp x false,hp x true,(Q.roomEnd_inj P st r).ne (by simp)⟩

def Ground.roomIndex (Q : Ground P J α (P.Sockets P.Widths)) (st : P.Lanes) (r : ℕ)
    (u : List (P.GraftDart α)) (hn : u.Nodup) (hl : u≠[])
    (hp : ∀ x : P.RoomJob r, ∀ b, Q.roomEnd P st r (x,b) ∈ u) :
    (Q.roomInput P st r u hn hl hp).Key ≃ P.RoomJob r where
  toFun i := (P.roomList r).get ⟨i.val,by simpa [Ground.roomInput,Ground.jobs] using i.isLt⟩
  invFun x := ⟨(P.roomList r).idxOf x,by
    simpa [Ground.roomInput,Ground.jobs] using (List.idxOf_lt_length_iff.mpr (P.roomList_complete r x))⟩
  left_inv i := by
    apply Fin.ext
    exact List.get_idxOf (P.roomList_clean r) _
  right_inv x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (P.roomList_complete r x))

end
end Kuratowski.OnePart.Plan
