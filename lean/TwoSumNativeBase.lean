import TwoSumBook
import Kuratowski.SpanningExtraction

/-! Side certificates use actual edge identities and put a known
virtual dart first in each of the two pole and two incident face words. -/
namespace Kuratowski.Rotation.TwoSum
open TwoSumBook DartDeletion
open scoped Classical
noncomputable section

def pairMap {A B : Type} (f : A→B) (p : A×A) : B×B := (f p.1,f p.2)

theorem pathArcs_map {A B : Type} (f : A→B) (a b : A) (w : List A) :
    pathArcs (f a) (w.map f) (f b)=(pathArcs a w b).map (pairMap f) := by
  induction w generalizing a with
  | nil => rfl
  | cons c cs ih => simp [pathArcs,pairMap,ih]

theorem cycleArcs_map {A B : Type} (f : A→B) (w : List A) :
    cycleArcs (w.map f)=(cycleArcs w).map (pairMap f) := by
  cases w with
  | nil => rfl
  | cons a xs => exact pathArcs_map f a a xs

theorem faceArcs_map {A B : Type} (f : A→B) (W : FaceBook A) :
    faceArcs (W.map (List.map f))=(faceArcs W).map (pairMap f) := by
  induction W with
  | nil => rfl
  | cons a r ih =>
    change cycleArcs (a.map f)++faceArcs (r.map (List.map f))=_
    rw [cycleArcs_map,ih]
    exact List.map_append.symm

theorem faceArcs_append {A : Type} (W U : FaceBook A) :
    faceArcs (W++U)=faceArcs W++faceArcs U :=
  List.flatMap_append

theorem rel_map {A B : Type} (f : A→B) (s : A→A) (t : B→B)
    (h : ∀ a,t (f a)=f (s a)) (W V : FaceBook A)
    (hr : ((faceArcs W).map (mapSource s)).Perm (faceArcs V)) :
    ((faceArcs (W.map (List.map f))).map (mapSource t)).Perm
      (faceArcs (V.map (List.map f))) := by
  rw [faceArcs_map,faceArcs_map,List.map_map]
  have H := hr.map (pairMap f)
  rw [List.map_map] at H
  have he : mapSource t ∘ pairMap f=pairMap f ∘ mapSource s := by
    funext p
    exact Prod.ext (h p.1) rfl
  rwa [he]

abbrev RealDart (E : Type) := E×Bool
abbrev SideDart (E : Type) := Option E×Bool

def virtual (E : Type) (b : Bool) : SideDart E := (none,b)

def realSide {E : Type} (p : RealDart E) : SideDart E := (some p.1,p.2)

def sideFlip {E : Type} (p : SideDart E) : SideDart E := (p.1,!p.2)

def owner {V E : Type} (G : Graph (Bool⊕V) E) (p : RealDart E) : Bool⊕V :=
  if p.2 then (G.ends p.1).2 else (G.ends p.1).1

def sideVertices {V E : Type} [Fintype V] (p : Bool→List (RealDart E))
    (i : V→List (RealDart E)) : FaceBook (SideDart E) :=
  (virtual E false :: (p false).map realSide) :: (virtual E true :: (p true).map realSide) ::
    (Finset.univ.toList : List V).map (fun v => (i v).map realSide)

def sideFaces {E : Type} (a b : List (RealDart E)) (F : FaceBook (RealDart E)) :
    FaceBook (SideDart E) :=
  (virtual E false :: a.map realSide) :: (virtual E true :: b.map realSide) ::
    F.map (List.map realSide)

structure Side {V E : Type} [Fintype V] [Fintype E] (G : Graph (Bool⊕V) E) where
  pole : Bool→List (RealDart E)
  inner : V→List (RealDart E)
  zero : List (RealDart E)
  one : List (RealDart E)
  residual : FaceBook (RealDart E)
  words : ∀ v, (Sum.elim pole inner v).Nodup ∧ Sum.elim pole inner v≠[]
  contents : ∀ v d,d∈Sum.elim pole inner v ↔ owner G d=v
  faces_nonempty : zero≠[] ∧ one≠[] ∧ ∀ f∈residual,f≠[]
  Vnodup : (sideVertices pole inner).flatten.Nodup
  Fnodup : (sideFaces zero one residual).flatten.Nodup
  relation : ((faceArcs (sideVertices pole inner)).map (mapSource sideFlip)).Perm
    (faceArcs (sideFaces zero one residual))
  euler : (sideFaces zero one residual).length+(sideVertices pole inner).length=
    Fintype.card E+3

namespace Side
variable {V E : Type} [Fintype V] [Fintype E] {G : Graph (Bool⊕V) E}
variable (S : Side G)
abbrev vert := sideVertices S.pole S.inner
abbrev face := sideFaces S.zero S.one S.residual
end Side

section Glue
variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
variable {G : Graph (Bool⊕A) E} {H : Graph (Bool⊕B) F}

abbrev SumVert (A B : Type) := Bool⊕(A⊕B)
abbrev SumEdge (E F : Type) := E⊕F
abbrev Marked (E F : Type) := SideDart E⊕SideDart F

def leftVertex : (Bool⊕A) ↪ SumVert A B :=
  ⟨Sum.elim Sum.inl (fun x => .inr (.inl x)),by
    intro x y he; cases x <;> cases y <;> simp_all⟩
def rightVertex : (Bool⊕B) ↪ SumVert A B :=
  ⟨Sum.elim Sum.inl (fun x => .inr (.inr x)),by
    intro x y he; cases x <;> cases y <;> simp_all⟩

def graph (G : Graph (Bool⊕A) E) (H : Graph (Bool⊕B) F) :
    Graph (SumVert A B) (SumEdge E F) :=
  ⟨Sum.elim (fun e => Prod.map leftVertex leftVertex (G.ends e))
    (fun f => Prod.map rightVertex rightVertex (H.ends f))⟩

def lm (E F : Type) (b : Bool) : Marked E F := .inl (virtual E b)
def rm (E F : Type) (b : Bool) : Marked E F := .inr (virtual F b)
def realLeft (p : E×Bool) : Marked E F := .inl (realSide p)
def realRight (p : F×Bool) : Marked E F := .inr (realSide p)

def m (p : Marked E F) : Marked E F :=
  match p with
  | .inl (some e,b) => .inl (some e,!b)
  | .inr (some f,b) => .inr (some f,!b)
  | .inl (none,b) => .inl (none,b)
  | .inr (none,b) => .inr (none,b)

omit [Fintype E] [Fintype F] in
theorem m_fixes_all :
    ∀ x∈marks (lm E F false) (lm E F true) (rm E F false) (rm E F true),
      ∀ p : Marked E F,m p=x ↔ p=x := by
  intro x hx p
  simp only [marks,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    rcases p with ⟨(e|_),b⟩|⟨(f|_),b⟩ <;> cases b <;> simp [m,lm,rm,virtual]

omit [Fintype E] [Fintype F] in
theorem m_with_virtual (p : Marked E F) :
    cross (lm E F false) (rm E F false) (lm E F true) (rm E F true) (m p)=
      Sum.elim (Sum.inl ∘ sideFlip) (Sum.inr ∘ sideFlip) p := by
  rcases p with ⟨(e|_),b⟩|⟨(f|_),b⟩ <;> cases b <;>
    simp [cross,swapDart,m,lm,rm,virtual,sideFlip]

def sideQuad (P : List (RealDart E)) (Q : List (RealDart E))
    (R : List (RealDart F)) (S : List (RealDart F))
    (l : FaceBook (RealDart E)) (r : FaceBook (RealDart F)) : Quad (Marked E F) :=
  ⟨P.map realLeft,Q.map realLeft,R.map realRight,S.map realRight,
    l.map (List.map realLeft)++r.map (List.map realRight)⟩

def vertexQuad (L : Side G) (R : Side H) : Quad (Marked E F) :=
  sideQuad (L.pole false) (L.pole true) (R.pole false) (R.pole true)
    ((Finset.univ.toList : List A).map L.inner) ((Finset.univ.toList : List B).map R.inner)

def faceQuad (L : Side G) (R : Side H) : Quad (Marked E F) :=
  sideQuad L.zero L.one R.zero R.one L.residual R.residual

omit [Fintype E] [Fintype F] in
private theorem combine (L : FaceBook (SideDart E)) (R : FaceBook (SideDart F))
    (p q : List (RealDart E)) (r s : List (RealDart F))
    (l : FaceBook (RealDart E)) (t : FaceBook (RealDart F))
    (hL : L=sideFaces p q l) (hR : R=sideFaces r s t) :
    (L.map (List.map Sum.inl)++R.map (List.map Sum.inr)).Perm
      ((sideQuad p q r s l t).old (lm E F false) (lm E F true) (rm E F false) (rm E F true)) := by
  rw [hL,hR]
  simp only [sideFaces,sideQuad,lm,rm,Quad.old,List.map_cons,List.map_map,Function.comp_def,
    List.cons_append]
  apply List.Perm.cons
  apply List.Perm.cons
  let Lr : FaceBook (Marked E F) := l.map (List.map realLeft)
  let Rr : FaceBook (Marked E F) := t.map (List.map realRight)
  let u := rm E F false :: r.map realRight
  let v := rm E F true :: s.map realRight
  change (Lr++u::v::Rr).Perm (u::v::(Lr++Rr))
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    (List.perm_append_comm (l₁:=Lr) (l₂:=[u,v])).append_right Rr

theorem vertexQuad_perm (L : Side G) (R : Side H) :
    (L.vert.map (List.map Sum.inl)++R.vert.map (List.map Sum.inr)).Perm
      ((vertexQuad L R).old (lm E F false) (lm E F true) (rm E F false) (rm E F true)) := by
  apply combine
  · simp [sideVertices,sideFaces,List.map_map,Function.comp_def]
  · simp [sideVertices,sideFaces,List.map_map,Function.comp_def]

theorem faceQuad_perm (L : Side G) (R : Side H) :
    (L.face.map (List.map Sum.inl)++R.face.map (List.map Sum.inr)).Perm
      ((faceQuad L R).old (lm E F false) (lm E F true) (rm E F false) (rm E F true)) :=
  combine _ _ _ _ _ _ _ _ rfl rfl

#print axioms vertexQuad_perm
#print axioms faceQuad_perm
end Glue
end
end Kuratowski.Rotation.TwoSum
