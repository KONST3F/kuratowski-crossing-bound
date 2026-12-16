import Kuratowski.SeamMeet

/-! A colour-level one-vertex sum. The two selected slots are consecutive
in the result, regardless of how often the same colour occurs elsewhere.
Only the occurrence at the stated row head is used. -/
namespace Kuratowski.Rotation.Painted
open Classical
noncomputable section
variable {α β E : Type} [DecidableEq α] [DecidableEq β]

theorem Scene.first_row {S : Scene α E} {a : Option E} {A : List (Option E)} {P : Bag E}
    (h : S.rows.Perm ((a::A)::P)) :
    ∃ x X R, S.W.Perm ((x::X)::R) ∧ S.ink x = a ∧ X.map S.ink = A ∧
      (R.map (List.map S.ink)).Perm P := by
  have hm := h.mem_iff.mpr List.mem_cons_self
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
  obtain ⟨L,R,hLR⟩ := List.mem_iff_append.mp hw
  have p : S.W.Perm (w::(L++R)) := by rw [hLR]; exact List.perm_middle
  have hr := (p.map (List.map S.ink)).symm.trans h
  rw [List.map_cons,he] at hr
  cases w with
  | nil => cases he
  | cons x X =>
    obtain ⟨ha,hA⟩ := List.cons.inj he
    exact ⟨x,X,L++R,p,ha,hA,List.Perm.cons_inv hr⟩

omit [DecidableEq α] in
theorem join_at_heads {U V R T : FaceBook α} {x y : α} {X Y : List α}
    (hU : U.Perm ((x::X)::R)) (hV : V.Perm ((y::Y)::T)) :
    ∃ z ∈ V.flatten, Nonempty (VertexJoin x z (U++V) ((x::y::(Y++X))::(R++T))) := by
  let L := (y::Y).dropLast
  let z := (y::Y).getLast (List.cons_ne_nil _ _)
  have he : L ++ [z] = y::Y := List.dropLast_append_getLast (List.cons_ne_nil _ _)
  have hz : z ∈ V.flatten :=
    List.mem_flatten.mpr ⟨_,hV.mem_iff.mpr List.mem_cons_self,List.getLast_mem _⟩
  let f : Front x (U++V) := ⟨[],X,R++V,hU.append_right V⟩
  let g : Front z f.rest := ⟨L,[],R++T,by
    change (R++V).Perm ((L++[z])::R++T)
    rw [he]
    exact (hV.append_left R).trans List.perm_middle⟩
  refine ⟨z,hz,⟨⟨f,g,?_⟩⟩⟩
  have hw : (L++z::X) = y::(Y++X) := by
    have H := congrArg (fun w => w ++ X) he
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using H
  change _ = (x::(([] ++ L)++z::(X++[])))::(R++T)
  rw [List.nil_append,List.append_nil,hw]

theorem Apart.wedge {S T : Scene α E} (hs : Apart S T) (eq : S.ink = T.ink)
    {A B : List (Option E)} {a b : Option E} {P Q : Bag E}
    (h : S.rows.Perm ((a::A)::P)) (k : T.rows.Perm ((b::B)::Q)) :
    Real ((a::b::(B++A))::(P++Q)) := by
  obtain ⟨x,X,R,hX,hx,hA,hP⟩ := Scene.first_row h
  obtain ⟨y,Y,U,hY,hy,hB,hQ⟩ := Scene.first_row k
  obtain ⟨z,hz,⟨j⟩⟩ := join_at_heads hX hY
  have hmem : x ∈ S.W.flatten :=
    List.mem_flatten.mpr ⟨_,hX.mem_iff.mpr List.mem_cons_self,List.mem_cons_self⟩
  obtain ⟨G,hG,_,hi⟩ := hs.join eq hmem hz j
  apply G.real.perm
  rw [← eq] at hy hB hQ
  rw [Scene.rows,hG,hi,List.map_cons,List.map_cons,List.map_cons,List.map_append,
    List.map_append,hx,hy,hA,hB]
  exact List.Perm.cons _ (hP.append hQ)

theorem wedge (A B : List (Option E)) (a b : Option E) (P Q : Bag E)
    (h : Real ((a::A)::P)) (k : Real ((b::B)::Q)) :
    Real ((a::b::(B++A))::(P++Q)) := by
  obtain ⟨α,dα,iα,S,h⟩ := h
  obtain ⟨β,dβ,iβ,T,k⟩ := k
  let g := Sum.elim S.ink T.ink
  let L := S.rename Sum.inl Sum.inl_injective g (fun _ => rfl)
  let R := T.rename Sum.inr Sum.inr_injective g (fun _ => rfl)
  have H : Apart L R := by
    intro x hx hy
    change x ∈ (S.W.map (List.map (Sum.inl : α → α ⊕ β))).flatten at hx
    change x ∈ (T.W.map (List.map (Sum.inr : β → α ⊕ β))).flatten at hy
    rw [flat_rename] at hx hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,ht⟩ := List.mem_map.mp hy
    cases ht
  apply H.wedge rfl
  · rw [show L.rows = S.rows from S.rename_rows _ _ _ _]
    exact h
  · rw [show R.rows = T.rows from T.rename_rows _ _ _ _]
    exact k

#print axioms wedge
end
end Kuratowski.Rotation.Painted
