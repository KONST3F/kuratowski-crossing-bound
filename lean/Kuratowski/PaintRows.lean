import Kuratowski.TwinPaint

/-! A colour-labelled spherical rotation determines an honest decorated
book. Its auxiliary slots need not be paired and its unpainted ribbons
need not be kept in the graph. Every real ribbon, however, must leave
its initial vertex. No order of the edge fragments is an input. -/
namespace Kuratowski.Twin
open Classical Rotation PlanarizationSeed SupportCuts PL.FragmentRecovery
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {α V E Z : Type} [DecidableEq α] {F : Finset E}

omit [DecidableEq α] in
private theorem unique_ribbon {R : List (α×α)} {p q : α×α} {a : α}
    (nd : (pairedDarts R).Nodup) (hp : p∈R) (hq : q∈R)
    (hu : a=p.1 ∨ a=p.2) (hv : a=q.1 ∨ a=q.2) : p=q := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hq
  have H := List.pairwise_iff_get.mp
    (List.nodup_flatMap.mp (show (R.flatMap fun p => [p.1,p.2]).Nodup from nd)).2
  have h₁ : a ∈ [(R.get i).1,(R.get i).2] := by simpa using hu
  have h₂ : a ∈ [(R.get j).1,(R.get j).2] := by simpa using hv
  rcases lt_trichotomy i j with h|rfl|h
  · exact (H i j h h₁ h₂).elim
  · rfl
  · exact (H j i h h₂ h₁).elim

structure Rows (Z : Type) (W : FaceBook α) where
  word : Z → List α
  mem : ∀ z, word z ∈ W
  onto : ∀ w∈W,∃ z, word z=w
  inj : Function.Injective word

omit [DecidableEq α] in
theorem rows_of_perm {W : FaceBook α} {L : List Z} {f : Z→List α}
    (hn : W.flatten.Nodup) (hw : ∀ w∈W,w≠[])
    (all : ∀ z,z∈L) (hp : (L.map f).Perm W) : Function.Injective f := by
  have nd : W.Nodup := by
    refine (List.nodup_flatten.mp hn).2.imp_of_mem ?_
    intro x y hx _ h e
    subst y
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hw _ hx)
    exact h ha ha
  exact fun x y h => List.inj_on_of_nodup_map (hp.nodup_iff.mpr nd) (all x) (all y) h

namespace Rows
variable {W : FaceBook α} {R : List (α×α)} {φ : α → Option F}
    (B : Rows Z W) (S : Surface W R) (h : ValidPaint W R φ)

omit [DecidableEq α] in
theorem slot_ex (a : α) (ha : a∈W.flatten) : ∃ z, a∈B.word z := by
    obtain ⟨w,hw,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨z,rfl⟩ := B.onto w hw
    exact ⟨z,ha⟩

def slot (a : α) (ha : a∈W.flatten) : Z := Classical.choose (B.slot_ex a ha)

omit [DecidableEq α] in
theorem at_slot (a : α) (ha : a∈W.flatten) : a∈B.word (B.slot a ha) := Classical.choose_spec (B.slot_ex a ha)

def live (R : List (α×α)) (φ : α → Option F) : Finset (α×α) :=
  R.toFinset.filter (fun p => φ p.1≠none)

theorem live_mem (e : live R φ) : e.val ∈ R ∧ φ e.val.1≠none := by
  simpa only [live,Finset.mem_filter,List.mem_toFinset] using e.property

def graph (S : Surface W R) (φ : α → Option F) : Graph Z (live R φ) where
  ends e := (B.slot e.val.1 (S.valid _ (live_mem e).1).1,
    B.slot e.val.2 (S.valid _ (live_mem e).1).2.1)

include h in
theorem loopless : (B.graph S φ).Loopless := by
  intro e he
  have hs := (h e.val.1 (S.valid _ (live_mem e).1).1 (live_mem e).2).2.2
  rw [treeMate_left_of_mem S.unique (live_mem e).1] at hs
  have h₁ : e.val.1∈B.word ((B.graph S φ).ends e).1 := B.at_slot _ (S.valid _ (live_mem e).1).1
  have h₂ : e.val.2∈B.word ((B.graph S φ).ends e).2 := B.at_slot _ (S.valid _ (live_mem e).1).2.1
  rw [he] at h₁
  exact hs ⟨_,B.mem _,h₁,h₂⟩

def darts {T C : List (α×α)} (per : (T++C).Perm R) (φ : α→Option F) :
    GraphDarts (B.graph S φ) Finset.univ W T C where
  word := B.word
  word_mem := B.mem
  word_inj := B.inj
  darts e := e.val.val
  left_mem e := B.at_slot _ (S.valid _ (live_mem e.val).1).1
  right_mem e := B.at_slot _ (S.valid _ (live_mem e.val).1).2.1
  ribbon e := .inl (per.mem_iff.mpr (live_mem e.val).1)
  unique e f hn _ he hf := hn (Subtype.ext (Subtype.ext
    (unique_ribbon S.unique (live_mem e.val).1 (live_mem f.val).1 he hf)))

include S h in
theorem paired (e : live R φ) : φ e.val.1=φ e.val.2 := by
  have hp := (h _ (S.valid _ (live_mem e).1).1 (live_mem e).2).2.1
  rwa [treeMate_left_of_mem S.unique (live_mem e).1,eq_comm] at hp

include S h in
theorem covered (a : α) (ha : a∈W.flatten) (hn : φ a≠none) :
    ∃ e : (Finset.univ : Finset (live R φ)), a=e.val.val.1 ∨ a=e.val.val.2 := by
  obtain ⟨hn',hh,_⟩ := h a ha hn
  rcases (treeMate_spec S.unique a).resolve_left hn' with p|p
  · have hm : (a,treeMate R a)∈live R φ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p,hn⟩
    exact ⟨⟨⟨_,hm⟩,Finset.mem_univ _⟩,.inl rfl⟩
  · have hm : (treeMate R a,a)∈live R φ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p,fun h => hn (hh.symm.trans h)⟩
    exact ⟨⟨⟨_,hm⟩,Finset.mem_univ _⟩,.inr rfl⟩

end Rows

/-- Assign all vertex names from any explicit enumeration. -/
def Rows.of_perm {W : FaceBook α} {L : List Z} {f : Z→List α}
    (hn : W.flatten.Nodup) (hw : ∀ w∈W,w≠[])
    (all : ∀ z,z∈L) (hp : (L.map f).Perm W) : Rows Z W where
  word := f
  mem z := hp.mem_iff.mp (List.mem_map.mpr ⟨z,all z,rfl⟩)
  onto _ hw := by
    obtain ⟨z,_,he⟩ := List.mem_map.mp (hp.mem_iff.mpr hw)
    exact ⟨z,he⟩
  inj := rows_of_perm hn hw all hp

/-- Matching and the Euler count suffice; auxiliary ribbons are erased
only in the fragment graph, never from the spherical rotation. -/
theorem render_rows {G : Graph V E} {W : FaceBook α} {R : List (α×α)}
    {φ : α → Option F} {B : Type} [Fintype B] {m : ℕ}
    (H : Rows (Ordinary V B ⊕ Fin m) W) (S : Surface W R) (h : ValidPaint W R φ)
    (hv : Ends G F φ (fun v => H.word (.inl (.inl v))))
    (hb : ∀ b : B,∃ f,(H.word (.inl (.inr b))).map φ=[f,f])
    (a b : Fin m → Option F)
    (ht : ∀ k,(H.word (.inr k)).map φ = [a k,b k,a k,b k])
    (hn : ∀ k (e : F), a k = some e → b k ≠ some e) :
    ∃ D : Decorated G F, ∀ w,D.bill w = ∑ k,Pieces.ticket F w (a k)*Pieces.ticket F w (b k) := by
  obtain ⟨T,C,per,⟨book⟩⟩ := S.spanning
  let darts := H.darts S per φ
  let tags : TaggedVertices darts V B m := ⟨Equiv.refl _,fun k => by
    change (H.word (.inr k)).length = 4
    simpa using congrArg List.length (ht k)⟩
  let read : tags.Ledger G F :=
    ⟨H.onto,φ,fun e => Rows.paired S h e.val,Rows.covered S h,hv,hb,a,b,ht,hn⟩
  exact ⟨⟨α,inferInstance,_,_,B,inferInstance,m,H.graph S φ,H.loopless S h,Finset.univ,
    W,T,C,book,darts,tags,read⟩,fun _ => rfl⟩

#print axioms render_rows
end
end Kuratowski.Twin

