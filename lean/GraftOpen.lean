import GraftPainting

namespace Kuratowski.OnePart.Plan
open Classical CoreBridges Omega FrameAdapter Trace Protected PhysicalNotch RootedNotch Rotation Rotation.Graft
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} {G : Graph V E} {F : Finset E} {k : Kind}
variable [Fintype V] [LinearOrder V]
variable (P : Plan G F k)
variable {J α S : Type} [DecidableEq α]

private theorem pd_append {A : Type} (l r : List (A×A)) :
    pairedDarts (l++r) = pairedDarts l ++ pairedDarts r := List.flatMap_append

private theorem pd_flatMap {A C : Type} (cs : List C) (f : C → List (A × A)) :
    pairedDarts (cs.flatMap f) = cs.flatMap (fun x => pairedDarts (f x)) := by
  simp [pairedDarts,List.flatMap_assoc]

theorem component_token_mem (C : P.Com) (x : P.ComToken C) : x ∈ (P.componentStem C).vs.flatten := by
  let : Fintype (InsideV P.D F C) := Fintype.ofFinite _
  let : Fintype (InsideE P.D F C) := Fintype.ofFinite _
  let : Fintype (Foot P.D F C) := feetFintype P.D F C
  let : Fintype (P.Stubs C) := Fintype.ofFinite _
  exact RootedNotch.all_token (P.tree C) (stubOwner P.D F C (P.tree C) (P.a C))
    (rootOwner P.D F C (P.a C)) x

private theorem Ground.ps_spec (Q : Ground P J α S) (cs : List P.Com) (B : Surface (P.GraftDart α))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList)) :
    pairedDarts B.ps = (pairedDarts Q.ps).map Sum.inl ++ cs.flatMap
      (fun C => (pairedDarts (bands (P.tree C))).map (P.insideInk α C) ++
        [.inl (Q.anchor C),P.insideInk α C (rootPort (P.tree C))]) := by
  rw [he,pd_append,pd_flatMap]
  change pairedDarts (Q.ps.map (pairMap Sum.inl)) ++ _ = _
  rw [pairedDarts_map]
  congr 1
  apply List.flatMap_congr
  intro C _
  unfold Attachment.ribbonList Ground.attachment
  rw [pd_append]
  change pairedDarts ((bands (P.tree C)).map (pairMap (P.insideInk α C))) ++ _ = _
  rw [pairedDarts_map]
  rfl

theorem Ground.allSlots_mem (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C ∈ cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs))
    (s : S ⊕ Σ C : P.Com, P.ComHalf C) : Q.allSlots P s ∈ B.vs.flatten := by
  rw [hv,List.flatten_append]
  rcases s with s|⟨C,x⟩
  · apply List.mem_append_left
    change Sum.inl (Q.slot s) ∈ (Q.vs.map (List.map Sum.inl)).flatten
    rw [flatten_map]
    exact List.mem_map_of_mem (Q.opened s)
  · apply List.mem_append_right
    rw [List.flatten_eq_flatMap,List.flatMap_assoc]
    refine List.mem_flatMap.mpr ⟨C,hc C,?_⟩
    rw [List.flatMap_id]
    change P.insideInk α C (stub (P.tree C) (P.slotStub C x)) ∈
      (((P.componentStem C).vs).map (List.map (P.insideInk α C))).flatten
    rw [flatten_map]
    exact List.mem_map_of_mem (P.component_token_mem C _)

theorem Ground.allSlots_free (Q : Ground P J α S) (cs : List P.Com) (B : Surface (P.GraftDart α))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList))
    (s : S ⊕ Σ C : P.Com, P.ComHalf C) : Q.allSlots P s ∉ pairedDarts B.ps := by
  rw [Q.ps_spec P cs B he]
  intro H
  rcases List.mem_append.mp H with H|H
  · obtain ⟨d,hd,h⟩ := List.mem_map.mp H
    rcases s with s|⟨C,x⟩
    · exact Q.exposed s (Sum.inl.inj h ▸ hd)
    · cases h
  · obtain ⟨C,_,H⟩ := List.mem_flatMap.mp H
    rcases List.mem_append.mp H with H|H
    · obtain ⟨d,hd,h⟩ := List.mem_map.mp H
      rcases s with s|⟨D,x⟩
      · cases h
      · have ht := congrArg Sigma.fst (Sum.inr.inj h)
        change C=D at ht
        subst D
        have hh := (P.insideInk α C).injective h
        apply RootedBook.liveToken_not_band (P.tree C) (.inl (P.slotStub C x))
        change stub (P.tree C) (P.slotStub C x) ∈ pairedDarts (bands (P.tree C))
        rwa [← hh]
    · rcases List.mem_cons.mp H with h|h
      · rcases s with s|⟨D,x⟩
        · exact Q.apart C s (Sum.inl.inj h.symm)
        · cases h
      · have h := List.mem_singleton.mp h
        rcases s with s|⟨D,x⟩
        · cases h
        · have ht := congrArg Sigma.fst (Sum.inr.inj h)
          change D=C at ht
          subst D
          have hh := (P.insideInk α C).injective h
          cases hh

theorem Ground.unpaired_all (Q : Ground P J α S) (cs : List P.Com) (hc : ∀ C, C∈cs)
    (B : Surface (P.GraftDart α))
    (hv : B.vs = (Q.liftSurface P).vs ++ cs.flatMap (fun C => (Q.attachment P C).tree.vs))
    (he : B.ps = (Q.liftSurface P).ps ++ cs.flatMap (fun C => (Q.attachment P C).ribbonList))
    {d : P.GraftDart α} (hd : d ∈ B.vs.flatten) (hreal : Q.allColour P d ≠ none) :
    d ∈ pairedDarts B.ps ∨ ∃ s, Q.allSlots P s = d := by
  rw [Q.ps_spec P cs B he]
  rcases d with x|⟨C,x⟩
  · rw [hv,List.flatten_append] at hd
    have hu : x∈Q.vs.flatten := by
      rcases List.mem_append.mp hd with hd|hd
      · change Sum.inl x ∈ (Q.vs.map (List.map Sum.inl)).flatten at hd
        rw [flatten_map] at hd
        exact (List.mem_map_of_injective Sum.inl_injective).mp hd
      · rw [List.flatten_eq_flatMap,List.flatMap_assoc] at hd
        obtain ⟨C,_,hh⟩ := List.mem_flatMap.mp hd
        rw [List.flatMap_id] at hh
        change Sum.inl x ∈ (((P.componentStem C).vs).map (List.map (P.insideInk α C))).flatten at hh
        rw [flatten_map] at hh
        obtain ⟨d,_,he⟩ := List.mem_map.mp hh
        cases he
    rcases Q.occupied x hu hreal with h|⟨C,rfl⟩|⟨s,rfl⟩
    · exact .inl (List.mem_append_left _ (List.mem_map_of_mem h))
    · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨C,hc C,List.mem_append_right _ List.mem_cons_self⟩))
    · exact .inr ⟨.inl s,rfl⟩
  · by_cases hp : x∈pairedDarts (bands (P.tree C))
    · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨C,hc C,List.mem_append_left _ (List.mem_map_of_mem hp)⟩))
    rcases P.token_unpaired C x hreal hp with rfl|⟨s,rfl⟩
    · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨C,hc C,List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩))
    · let u := P.physicalSlot C s
      have hh : P.slotStub C u = s := half_injective _ _ _ _ _ (P.slotStub_spec C u)
      exact .inr ⟨.inr ⟨C,u⟩,by
        change P.insideInk α C (stub (P.tree C) (P.slotStub C u)) = _
        rw [hh]
        rfl⟩

end
end Kuratowski.OnePart.Plan
