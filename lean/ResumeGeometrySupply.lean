import ResumeGeometryInput

/-! A uniform finite dart supply for all rooms. The old alphabet is
embedded literally. A new dart remembers a room, an ordered pair of
its local chord indices, and one of four sides; no infinite reservoir
and no choice of fresh labels is required. -/

namespace Kuratowski.Rotation.Sweep
open RoomSeams Classical
noncomputable section

variable {α R K Z : Type} [DecidableEq α]

structure Rooms (α R K Z : Type) where
  room : R → Input α
  vertex : α → K
  colour : α → Z
  apart : ∀ r p, p ∈ (room r).pairs → vertex p.1 ≠ vertex p.2
  painted : ∀ r p, p ∈ (room r).pairs → colour p.1 = colour p.2

namespace Rooms
variable (W : Rooms α R K Z)

abbrev Keys (r : R) := (W.room r).Key
abbrev Patch := Σ r : R, W.Keys r × W.Keys r
abbrev Dart := α ⊕ (W.Patch × Fin 4)
abbrev Corner := K ⊕ W.Patch
abbrev old : α ↪ W.Dart := Function.Embedding.inl
def location : W.Dart → W.Corner
  | .inl a => .inl (W.vertex a)
  | .inr (p,_) => .inr p

def shade (r : R) (i : W.Keys r) := W.colour ((W.room r).job i).1

def dye : W.Dart → Z
  | .inl a => W.colour a
  | .inr (⟨r,i,j⟩,s) => if s=0 ∨ s=2 then W.shade r i else W.shade r j

def stamp (r : R) : W.Keys r × W.Keys r ↪ W.Corner :=
  (Function.Embedding.sigmaMk (β:=fun r => W.Keys r × W.Keys r) r).trans Function.Embedding.inr

def stock (r : R) : Stock W.Dart (W.Keys r) W.Corner Z where
  fresh := ⟨fun p => .inr (⟨r,p.1,p.2.1⟩,p.2.2),by
    rintro ⟨i,j,a⟩ ⟨i',j',b⟩ h
    obtain ⟨hh,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
    have he : (i,j) = (i',j') := eq_of_heq (Sigma.mk.inj hh).2
    cases he
    rfl⟩
  vertex := W.location
  colour := W.dye
  ink := W.shade r
  node := W.stamp r
  location _ _ _ := rfl
  tint _ _ _ := rfl

omit [DecidableEq α] in
theorem capacity [Fintype R] :
    Fintype.card W.Patch = ∑ r : R, (W.room r).pairs.length ^ 2 := by
  simp [Patch,Keys,Input.Key,Fintype.card_sigma,pow_two]

abbrev board (r : R) := (W.room r).board.expand W.old

theorem ready (r : R) : (W.stock r).Ready (W.board r) where
  paint p _ := by
    change W.colour ((W.room r).place p) = W.colour ((W.room r).job p.1).1
    rcases List.mem_cons.mp ((W.room r).member p) with h|h
    · rw [h]
    · rw [List.mem_singleton.mp h]
      exact (W.painted r _ (List.get_mem _ p.1)).symm
  separate i _ := by
    change Sum.inl (β:=W.Patch) (W.vertex ((W.room r).place (i,false))) ≠
      .inl (W.vertex ((W.room r).place (i,true)))
    have hn : W.vertex ((W.room r).job i).1 ≠ W.vertex ((W.room r).job i).2 :=
      W.apart r _ (List.get_mem _ _)
    rcases (W.room r).directions i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact fun h => hn (Sum.inl.inj h)
    · exact fun h => hn (Sum.inl.inj h.symm)
  available i j _ x hx := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    exact Sum.inr_ne_inl

def compiled (r : R) := Stock.compile (W.ready r)
def cell (r : R) := (W.compiled r).chamber

theorem boundary (r : R) : (W.cell r).boundary = (W.room r).word.map W.old :=
  (W.compiled r).boundary

theorem cost (r : R) (wt : Z → ℕ) :
    fee W.dye wt (W.cell r).interior ≤ (W.room r).total W.colour wt := by
  have h := (W.compiled r).weighted (W.room r).order wt
  change _ ≤ ∑ p ∈ ((W.room r).board.expand W.old).ordered (W.room r).order,
    wt (W.shade r p.1) * wt (W.shade r p.2) at h
  rw [(W.room r).expand_charges] at h
  exact h

theorem record (r : R) {u : List W.Dart} (hu : u ∈ (W.cell r).interior) :
    ∃ i j, (W.room r).alternates i j ∧ u = (W.stock r).tile i j := by
  obtain ⟨i,j,hc,hw⟩ := (W.compiled r).recorded _ hu
  exact ⟨i,j,((W.room r).clashes_iff _ _).mp ((Board.expand_clashes _ _ _ _).mp hc),hw⟩

theorem inner_tag (r : R) {x : W.Dart} (hx : x ∈ (W.cell r).interior.flatten) :
    ∃ i j, W.location x = .inr ⟨r,i,j⟩ := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatten.mp hx
  obtain ⟨i,j,_,rfl⟩ := W.record _ hu
  exact ⟨i,j,(W.stock r).tile_loc hm⟩

theorem old_absent (r : R) (x : α) : W.old x ∉ (W.cell r).interior.flatten := by
  intro hx
  obtain ⟨i,j,h⟩ := W.inner_tag r hx
  cases h

theorem cell_ends (r : R) (x : W.Dart) : x ∈ pairedDarts (W.cell r).edges ↔
    (∃ d ∈ pairedDarts (W.room r).pairs, W.old d = x) ∨ x ∈ (W.cell r).interior.flatten := by
  change x ∈ pairedDarts (W.compiled r).chamber.edges ↔ _
  rw [(W.compiled r).ends,Board.expand_used]
  simp only [Input.used_iff]
  rfl

theorem old_used (r : R) (x : α) :
    W.old x ∈ pairedDarts (W.cell r).edges ↔ x ∈ pairedDarts (W.room r).pairs := by
  rw [W.cell_ends,or_iff_left (W.old_absent r x)]
  constructor
  · rintro ⟨d,hd,he⟩
    exact W.old.injective he ▸ hd
  · exact fun h => ⟨x,h,rfl⟩

theorem old_work (r : R) (x : α) :
    W.old x ∈ (W.cell r).work ↔ x ∈ (W.room r).word := by
  rw [Chamber.work,W.boundary,List.mem_append,or_iff_left (W.old_absent r x)]
  simp

theorem work_cases (r : R) (x : W.Dart) (hx : x ∈ (W.cell r).work) :
    (∃ a ∈ (W.room r).word, W.old a = x) ∨ (∃ i j, W.location x = .inr ⟨r,i,j⟩) := by
  rcases List.mem_append.mp hx with h|h
  · rw [W.boundary] at h
    exact .inl (List.mem_map.mp h)
  · exact .inr (W.inner_tag r h)

end Rooms
end
end Kuratowski.Rotation.Sweep
#print axioms Kuratowski.Rotation.Sweep.Rooms.cost
#print axioms Kuratowski.Rotation.Sweep.Rooms.capacity
