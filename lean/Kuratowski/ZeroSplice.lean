import Kuratowski.ZeroDecode
import Kuratowski.RimObstructions

/-! Division of the dart set into four disjoint pieces during a vertex
split. This is purely incidence bookkeeping, not a planarity test. -/
namespace Kuratowski.Zero
open Rotation CircularOwnership
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) (p : Bool ↪ V)
def Away (x : V) := ∀ b,x≠p b
def Contact (x : V) := ∃ b,Adj G (p b) x
def Old (d : V×V) := Away p d.1 ∧ Away p d.2 ∧ Adj G d.1 d.2
def Spoke (d : V×V) := Away p d.1 ∧ ¬Away p d.2 ∧ Adj G d.1 d.2
def pair (s : Bool) : V×V := (p s,p (!s))
def ledger (s : Bool) (O L : List (V×V)) :=
  [pair p s,(pair p s).swap] ++ (L.map Prod.swap ++ (O++L))

theorem inside (x : V) : ¬Away p x ↔ ∃ b,x=p b := by simp [Away]; tauto
theorem pole (b : Bool) : ¬Away p (p b) := fun h => h b rfl

theorem pair_iff (s : Bool) (hG : G.Loopless) (link : Adj G (p false) (p true))
    (d : V×V) :
    d ∈ [pair p s,(pair p s).swap] ↔ ¬Away p d.1 ∧ ¬Away p d.2 ∧ Adj G d.1 d.2 := by
  constructor
  · intro hm
    have hh : Adj G (p s) (p (!s)) := by cases s; exact link; exact link.symm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact ⟨pole _ _,pole _ _,hh⟩
    · exact ⟨pole _ _,pole _ _,hh.symm⟩
  · rintro ⟨ha,hb,h⟩
    obtain ⟨a,ea⟩ := (inside p _).mp ha
    obtain ⟨b,eb⟩ := (inside p _).mp hb
    have hne : a≠b := fun e => h.ne hG (ea.trans ((congrArg p e).trans eb.symm))
    obtain ⟨x,y⟩ := d
    change x=p a at ea
    change y=p b at eb
    subst x y
    cases s <;> cases a <;> cases b <;> simp [pair] at hne ⊢

theorem swap_iff (L : List (V×V)) (hl : ∀ d,d∈L ↔ Spoke G p d) (d : V×V) :
    d ∈ L.map Prod.swap ↔ ¬Away p d.1 ∧ Away p d.2 ∧ Adj G d.1 d.2 := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨h1,h2,h3⟩ := (hl a).mp ha
    exact ⟨h2,h1,h3.symm⟩
  · rintro ⟨h1,h2,h3⟩
    exact List.mem_map.mpr ⟨d.swap,(hl _).mpr ⟨h2,h1,h3.symm⟩,rfl⟩

theorem ledger_iff (s : Bool) (hG : G.Loopless) (link : Adj G (p false) (p true))
    {O L : List (V×V)} (ho : ∀ d,d∈O ↔ Old G p d) (hl : ∀ d,d∈L ↔ Spoke G p d)
    (d : V×V) : d∈ledger p s O L ↔ Adj G d.1 d.2 := by
  simp only [ledger,List.mem_append,pair_iff G p s hG link,swap_iff G p L hl,ho,hl,Old,Spoke]
  tauto

theorem ledger_nd (s : Bool) (hG : G.Loopless) (link : Adj G (p false) (p true))
    {O L : List (V×V)} (ho : ∀ d,d∈O ↔ Old G p d) (hl : ∀ d,d∈L ↔ Spoke G p d)
    (hO : O.Nodup) (hL : L.Nodup) : (ledger p s O L).Nodup := by
  have hp : pair p s ≠ (pair p s).swap := fun e =>
    (show s≠ !s by cases s <;> decide) (p.injective (congrArg Prod.fst e))
  refine List.nodup_append.mpr ⟨by simp [hp],List.nodup_append.mpr ⟨hL.map Prod.swap_injective,
    List.nodup_append.mpr ⟨hO,hL,?_⟩,?_⟩,?_⟩
  · rintro d hd _ h rfl
    exact ((hl _).mp h).2.1 ((ho _).mp hd).2.1
  · rintro d hd _ h rfl
    have h1 := ((swap_iff G p L hl d).mp hd).1
    rcases List.mem_append.mp h with h|h
    · exact h1 ((ho _).mp h).1
    · exact h1 ((hl _).mp h).1
  · rintro d hd _ h rfl
    have hh := (pair_iff G p s hG link d).mp hd
    rcases List.mem_append.mp h with h|h
    · exact hh.2.1 ((swap_iff G p L hl d).mp h).2.1
    rcases List.mem_append.mp h with h|h
    · exact hh.1 ((ho _).mp h).1
    · exact hh.1 ((hl _).mp h).1

def expandedBook (s : Bool) (L R : List (V×V)) (slots : V×V→List (V×V))
    (W : FaceBook (V×V)) :=
  centers Prod.swap (pair p s) L R ++ expanded slots W

theorem splice_perm (s : Bool) (L R : List (V×V)) (slots : V×V→List (V×V))
    (W : FaceBook (V×V)) (hf : (W.flatten.flatMap slots).Perm (L++R)) :
    (expandedBook p s L R slots W).flatten.Perm (ledger p s W.flatten (L++R)) := by
  have hc : (centers Prod.swap (pair p s) L R).flatten.Perm
      ([pair p s,(pair p s).swap] ++ (L++R).map Prod.swap) := by
    simp only [centers,List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,
      List.nil_append,List.map_append]
    apply List.Perm.cons
    apply List.perm_middle.trans
    exact List.Perm.cons _ ((List.reverse_perm _).append (List.reverse_perm _))
  rw [expandedBook,List.flatten_append,expand_flatten,ledger,← List.append_assoc]
  exact hc.append ((expand_perm _ _).trans (hf.append_left _))

theorem splice_own (s : Bool) (X Y : List V) (slots : V×V→List (V×V))
    (W : FaceBook (V×V)) (hw : ∀ w∈W,∃ v,∀ d∈w,d.1=v)
    (hs : ∀ d,∀ x∈slots d,x.1=d.1) :
    ∀ w∈expandedBook p s (block p s X) (block p (!s) Y) slots W,∃ v,∀ d∈w,d.1=v := by
  intro w h
  rcases List.mem_append.mp h with hc|hw'
  · simp only [centers,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · refine ⟨p s,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · rfl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact block_end p ha
    · refine ⟨p (!s),?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · rfl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact block_end p ha
  · obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw'
    obtain ⟨v,hv⟩ := hw _ hm
    refine ⟨v,?_⟩
    intro d hd
    obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hd
    rcases List.mem_append.mp hd with h|h
    · exact (hs a d h).trans (hv a ha)
    · exact (List.mem_singleton.mp h) ▸ hv a ha

#print axioms splice_perm
end
end Kuratowski.Zero
