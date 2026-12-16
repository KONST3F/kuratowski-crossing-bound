import Kuratowski.ZeroSplice

/-! Reinsertion into a covering face of the contracted vertex. A contact at
both poles contributes two consecutive slots, without duplicating any edge. -/
namespace Kuratowski.Zero
open Rotation CircularOwnership
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) (p : Bool ↪ V)
  (c : List (V×V)) (f : V→Bool)

def onlyContacts (T : List V) := T.filter (fun x => decide (Contact G p x))
def slots (d : V×V) :=
  if d∈c ∧ Contact G p d.1 then tags p (SimpleRim.nativeOwner (G:=G) p) f d.1 else []
def marked (d : V×V) := (decide (Away p d.1)) != (decide (Away p d.2))

theorem contacts_mem {x : V} {T : List V} :
    x∈onlyContacts G p T ↔ x∈T ∧ Contact G p x := by simp [onlyContacts]

theorem contact_admit {x : V} (hx : Contact G p x) (b : Bool) :
    Admits (SimpleRim.nativeOwner (G:=G) p) x b ↔ Adj G (p b) x := by
  by_cases ht : ∃ e, G.Joins e (p true) x <;> by_cases hf : ∃ e, G.Joins e (p false) x <;>
    cases b <;> simp [SimpleRim.nativeOwner,Admits,ht,hf,Adj]
  exfalso
  obtain ⟨side,e,he⟩ := hx
  cases side
  · exact hf ⟨e,he⟩
  · exact ht ⟨e,he⟩

theorem slot_mem {d x : V×V} (h : x∈slots G p c f d) :
    d∈c ∧ x.1=d.1 ∧ ¬Away p x.2 ∧ Adj G x.1 x.2 := by
  unfold slots at h
  split at h
  next hct =>
    obtain ⟨he,b,hb,ha⟩ := (tags_mem _ _ _).mp h
    exact ⟨hct.1,he,(inside p _).mpr ⟨b,hb⟩,by rw [he,hb]; exact
      ((contact_admit G p hct.2 b).mp ha).symm⟩
  next => contradiction

theorem expand_contacts :
    c.flatMap (slots G p c f) = (onlyContacts G p (c.map Prod.fst)).flatMap
      (tags p (SimpleRim.nativeOwner (G:=G) p) f) := by
  suffices ∀ L : List (V×V), L⊆c → L.flatMap (slots G p c f) =
      (onlyContacts G p (L.map Prod.fst)).flatMap
        (tags p (SimpleRim.nativeOwner (G:=G) p) f) from this c (by exact fun _ h => h)
  intro L h
  induction L with
  | nil => rfl
  | cons d L ih =>
    have hd := h List.mem_cons_self
    have hh := ih (fun _ hx => h (List.mem_cons_of_mem _ hx))
    by_cases hc : Contact G p d.1 <;> simp [slots,hd,hc,onlyContacts] at hh ⊢ <;> rw [hh]

theorem spokes_iff (hA : ∀ d∈c,Away p d.1)
    (cover : ∀ x,Away p x → Contact G p x → x∈c.map Prod.fst)
    (x : V×V) : x∈c.flatMap (slots G p c f) ↔ Spoke G p x := by
  constructor
  · intro hm
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,he,hp,ha⟩ := slot_mem G p c f h
    exact ⟨he.symm ▸ hA d hd,hp,ha⟩
  · rintro ⟨hx,hy,ha⟩
    obtain ⟨b,hb⟩ := (inside p _).mp hy
    have hct : Contact G p x.1 := ⟨b,hb ▸ ha.symm⟩
    rw [expand_contacts]
    refine List.mem_flatMap.mpr ⟨x.1,(contacts_mem _ _).mpr ⟨cover _ hx hct,hct⟩,
      (tags_mem _ _ _).mpr ⟨rfl,b,hb,?_⟩⟩
    exact (contact_admit G p hct b).mpr (hb ▸ ha.symm)

theorem reinsert [Fintype V] [Fintype E] {W U : FaceBook (V×V)}
    (hG : G.IsSimple) (link : Adj G (p false) (p true)) (hn : ∀ v,∃ w,Adj G v w)
    (spoke : ∃ x,Away p x ∧ Contact G p x)
    (r : Raw W (c::U)) (inc : ∀ d,d∈W.flatten ↔ Old G p d)
    (count : W.length + 2 = Fintype.card V)
    (simple : (c.map Prod.fst).Nodup)
    (cover : ∀ x,Away p x → Contact G p x → x∈c.map Prod.fst)
    (split : SplitOrder (SimpleRim.nativeOwner (G:=G) p) (onlyContacts G p (c.map Prod.fst))) :
    Nonempty (Sphere G) := by
  let : Nonempty V := ⟨p false⟩
  have hc : (onlyContacts G p (c.map Prod.fst)).Nodup := simple.filter _
  obtain ⟨s,f,X,Y,hb⟩ := split_blocks p _ hc split
  let L := block p s X
  let R := block p (!s) Y
  let S := slots G p c f
  have hL : c.flatMap S ~r L++R := by rw [show S=slots G p c f from rfl,expand_contacts]; exact hb
  have hPerm := same_darts_of_src_perm W (c::U) _ r.eqn
  have hA (d : V×V) (hd : d∈c) : Away p d.1 :=
    ((inc _).mp (hPerm.mem_iff.mpr (List.mem_append_left _ hd))).1
  have hs (d : V×V) : d∈L++R ↔ Spoke G p d := hL.mem_iff.symm.trans (spokes_iff _ _ _ _ hA cover d)
  have hNN : L++R≠[] := by
    obtain ⟨x,hx,b,hb⟩ := spoke
    exact List.ne_nil_of_mem ((hs (x,p b)).mpr ⟨hx,pole _ _,hb.symm⟩)
  have hU (d : V×V) (hd : d∈U.flatten) : S d=[] := by
    have hnot : d∉c := fun hh => (List.nodup_append.mp r.facesND).2.2 d hh d hd rfl
    simp [S,slots,hnot]
  have hOld (d : V×V) (hd : d∈W.flatten) : marked p d=false ∧ marked p d.swap=false := by
    obtain ⟨h1,h2,_⟩ := (inc _).mp hd
    simp [marked,h1,h2]
  have hS (d : V×V) (_ : d∈W.flatten) (x : V×V) (hx : x∈S d) :
      marked p x=true ∧ marked p x.swap=true := by
    obtain ⟨hd,he,hp,_⟩ := slot_mem G p c f hx
    simp [marked,he,hA d hd,hp]
  obtain ⟨F,heq,hlen,hne⟩ := joinInside W c U S Prod.swap (fun _ => rfl) (marked p)
    (pair p s) L R r.eqn (fun d hd => r.faces _ (List.mem_cons_of_mem _ hd)) hU hOld hS
    (by simp [marked,pair,pole]) (by simp [marked,pair,pole]) hL hNN
  have hf : (W.flatten.flatMap S).Perm (L++R) := by
    apply (hPerm.flatMap_right S).trans
    rw [List.flatten_cons,List.flatMap_append,List.flatMap_eq_nil_iff.mpr hU,List.append_nil]
    exact hL.perm
  have hp := splice_perm p s L R S W hf
  have hN := hb.nodup_iff.mp (tags_flat_nd p _ f _ hc)
  let W' := expandedBook p s L R S W
  have hlenW : W'.length = W.length+2 := by simp [W',expandedBook,centers,expanded]
  have hraw : Raw W' F := by
    refine ⟨hp.nodup_iff.mpr (ledger_nd G p s hG.1 link inc hs r.nd hN),
      splice_own p s X Y S W r.own (fun _ _ h => (slot_mem G p c f h).2.1),hne,heq,?_⟩
    have hh : W'.flatten.length= (ledger p s W.flatten (L++R)).length := hp.length_eq
    simp only [ledger,List.length_append,List.length_cons,List.length_nil,List.length_map] at hh
    have he := r.euler
    rw [List.length_cons] at he
    rw [List.length_append] at hlen
    omega
  exact sphere_of_raw hraw hG (hlenW.trans count)
    (fun d => hp.mem_iff.trans (ledger_iff G p s hG.1 link inc hs d)) hn

#print axioms reinsert
end
end Kuratowski.Zero
