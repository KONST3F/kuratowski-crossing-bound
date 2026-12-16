import Kuratowski.ZeroContract

/-! The inverse contraction in the three-connected case. A failure to
split the native spokes produces a real labelled Kuratowski subdivision;
otherwise the book surgery reinserts both poles in the contracted face. -/
namespace Kuratowski.Zero
open Rotation FaceSimplicity
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

theorem nonisolated (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : 4≤Fintype.card V) (x : V) : ∃ y,Adj G x y := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp
    (Nat.lt_of_lt_of_le (by decide : 0<3) (PoleDeletion.neighbors_many x hG hc hV))
  exact ⟨y,(Finset.mem_filter.mp hy).2⟩

theorem has_spoke (hG : G.Loopless) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : 4≤Fintype.card V) (p : Bool ↪ V) : ∃ x,Away p x ∧ Contact G p x := by
  by_contra hn
  have hh : PoleDeletion.neighbors G (p false) ⊆ {p false,p true} := by
    intro x hx
    by_contra h
    have ha : Away p x := by
      intro b
      cases b
      · exact fun he => h (by simp [he])
      · exact fun he => h (by simp [he])
    exact hn ⟨x,ha,false,(Finset.mem_filter.mp hx).2⟩
  have hd := (PoleDeletion.neighbors_many (p false) hG hc hV).trans (Finset.card_le_card hh)
  have he := Finset.card_insert_le (p false) {p true}
  rw [Finset.card_singleton] at he
  omega

variable [LinearOrder V] {u v : V}
  (h : u≠v) [Fintype (SimpleContraction.Edge G h)]

theorem uncontract (hG : G.IsSimple) (hc : UnitRouting.Stage.DeletionThree G)
    (hV : 5≤Fintype.card V) (hNo : ∀ S,¬IsKuratowski G S)
    {e : E} (he : G.Joins e u v)
    (hQ : UnitRouting.Stage.DeletionThree (SimpleContraction.graph G h))
    (h4 : 4≤Fintype.card (SimpleContraction.Vertex v))
    (S : Sphere (SimpleContraction.graph G h)) :
    Nonempty (Sphere G) := by
  let : DecidableEq (SimpleContraction.Vertex v) := fun x y => Classical.propDecidable (x=y)
  let z := SimpleContraction.pole h
  have hq := SimpleContraction.isSimple G h
  obtain ⟨C⟩ := S.cover z hq.1 hQ h4
  let T := fromCover z C
  have hRaw := (T.raw (PoleDeletion.graph_simple z hq)).transport (verts h)
  let g := Prod.map (verts h) (verts h)
  let W := push g (push (directed (remGraph G h)) T.rot.initial)
  let c := (C.cover.map (directed (remGraph G h))).map g
  have hmem : c∈push g (push (directed (remGraph G h)) T.F) :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨C.cover,C.cover_mem,rfl⟩,rfl⟩
  obtain ⟨U,hr⟩ := hRaw.front hmem
  have hi (d : V×V) : d∈W.flatten ↔ Old G (poles h) d := by
    rw [show W=push g (push (directed (remGraph G h)) T.rot.initial) from rfl,
      push_flat,List.mem_map,← rem_iff G h hG.1]
    exact exists_congr fun x => and_congr_left' (T.incidence x)
  have hW : W.length + 2 = Fintype.card V := by
    simpa only [W,push,List.length_map,DartRotation.initial,Finset.length_toList,
      Finset.card_univ] using residual_count h (by omega)
  have hh := C.cover_size
  let : NeZero C.cover.length := ⟨by omega⟩
  let R := expandRim G h C.rim
  have hR : c.map Prod.snd=R.ports := by
    rw [show R=expandRim G h C.rim from rfl,expandRim_ports,C.rim_ports]
    simp only [c,g,List.map_map]
    rfl
  have hoff (s : Bool) (i : Fin C.cover.length) : poles h s≠R.vertex i :=
    Ne.symm (verts_away h (C.rim.vertex i) s)
  have hsplit := SimpleRim.native_contacts_split_or_kuratowski R (poles h) hoff e he (by omega)
  have hs := hsplit.resolve_right (fun ⟨X,hX⟩ => hNo X hX)
  have hct : SimpleRim.nativeContacts R (poles h) = onlyContacts G (poles h) R.ports := by
    unfold SimpleRim.nativeContacts onlyContacts
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [Contact,Adj]
  rw [hct] at hs
  have rot := hr.head_rotation List.mem_cons_self (fun x => decide (Contact G (poles h) x))
  rw [hR] at rot
  have hN : (c.map Prod.fst).Nodup := rot.1.nodup_iff.mpr (List.nodup_ofFn_ofInjective R.vertex.injective)
  have hC (x : V) (hx : Away (poles h) x) (ha : Contact G (poles h) x) : x∈c.map Prod.fst := by
    obtain ⟨i,hi⟩ := C.all_neighbors _ (contact_neighbor G h hx ha)
    exact rot.1.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,congrArg Subtype.val hi⟩)
  exact reinsert G (poles h) c hG ⟨e,he⟩ (nonisolated hG.1 hc (by omega))
    (has_spoke hG.1 hc (by omega) _) hr hi hW hN hC (CircularOwnership.split_rotate _ rot.2 hs)

#print axioms uncontract
end
end Kuratowski.Zero
