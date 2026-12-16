import WitnessTable
import WitnessArms
/-! Labelled two-part templates. Numbering of vertices: in the bipartite
prototype 0,1,2 are on the left and 3,4,5 are on the right, while in the
complete prototype they start at 0. Marks follow the prototype vertices,
then the exterior centers. Each checked word table lifts by Placement.native.
-/
namespace Kuratowski.FiniteWitness.Bank
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def old4 : Cut .K33 0 9 where
  carrier := Fin.elim0
  segment := fun i => ([⟨(0,0),.start,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 0)).getD i.val (⟨(0,0),.start,.finish⟩)
theorem old4_ok : Valid old4 := by decide +kernel

def old10 : Cut .K33 1 10 where
  carrier := fun i => ([(0,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 1)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old10_ok : Valid old10 := by decide +kernel

def old32 : Cut .K33 2 11 where
  carrier := fun i => ([(0,0),(0,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 2)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old32_ok : Valid old32 := by decide +kernel

def old50 : Cut .K33 2 11 where
  carrier := fun i => ([(0,0),(0,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 2)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old50_ok : Valid old50 := by decide +kernel

def old79 : Cut .K33 2 11 where
  carrier := fun i => ([(0,0),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 1⟩,⟨(1,1),.mark 1,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 2)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old79_ok : Valid old79 := by decide +kernel

def old100 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,0),(0,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.mark 2⟩,⟨(0,0),.mark 2,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old100_ok : Valid old100 := by decide +kernel

def old108 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,0),(0,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old108_ok : Valid old108 := by decide +kernel

def old126 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,0),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 2⟩,⟨(1,1),.mark 2,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old126_ok : Valid old126 := by decide +kernel

def old137 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,1),(0,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.mark 2⟩,⟨(0,2),.mark 2,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old137_ok : Valid old137 := by decide +kernel

def old142 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,1),(1,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.mark 2⟩,⟨(1,0),.mark 2,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old142_ok : Valid old142 := by decide +kernel

def old153 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(0,1),(1,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.mark 2⟩,⟨(1,2),.mark 2,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old153_ok : Valid old153 := by decide +kernel

def old166 : Cut .K33 3 12 where
  carrier := fun i => ([(0,0),(1,1),(2,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 1⟩,⟨(1,1),.mark 1,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.mark 2⟩,⟨(2,2),.mark 2,.finish⟩] : List (Segment .K33 3)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old166_ok : Valid old166 := by decide +kernel

def old169 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,0),(0,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.mark 2⟩,⟨(0,0),.mark 2,.mark 3⟩,⟨(0,0),.mark 3,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old169_ok : Valid old169 := by decide +kernel

def old172 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,0),(0,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.mark 2⟩,⟨(0,0),.mark 2,.finish⟩,⟨(0,1),.start,.mark 3⟩,⟨(0,1),.mark 3,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old172_ok : Valid old172 := by decide +kernel

def old175 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,0),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.mark 2⟩,⟨(0,0),.mark 2,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 3⟩,⟨(1,1),.mark 3,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old175_ok : Valid old175 := by decide +kernel

def old177 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,1),(0,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.mark 3⟩,⟨(0,1),.mark 3,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old177_ok : Valid old177 := by decide +kernel

def old180 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,1),(0,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.finish⟩,⟨(0,2),.start,.mark 3⟩,⟨(0,2),.mark 3,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old180_ok : Valid old180 := by decide +kernel

def old182 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,1),(1,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.mark 3⟩,⟨(1,0),.mark 3,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old182_ok : Valid old182 := by decide +kernel

def old185 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,1),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 3⟩,⟨(1,1),.mark 3,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old185_ok : Valid old185 := by decide +kernel

def old188 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(0,1),(1,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.mark 2⟩,⟨(0,1),.mark 2,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.mark 3⟩,⟨(1,2),.mark 3,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old188_ok : Valid old188 := by decide +kernel

def old191 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(1,1),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 2⟩,⟨(1,1),.mark 2,.mark 3⟩,⟨(1,1),.mark 3,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old191_ok : Valid old191 := by decide +kernel

def old194 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(1,1),(1,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 2⟩,⟨(1,1),.mark 2,.finish⟩,⟨(1,2),.start,.mark 3⟩,⟨(1,2),.mark 3,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old194_ok : Valid old194 := by decide +kernel

def old196 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,0),(1,1),(2,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.mark 1⟩,⟨(0,0),.mark 1,.finish⟩,⟨(0,1),.start,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.mark 2⟩,⟨(1,1),.mark 2,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.mark 3⟩,⟨(2,2),.mark 3,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old196_ok : Valid old196 := by decide +kernel

def old198 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,1),(0,2),(1,0)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.mark 2⟩,⟨(0,2),.mark 2,.finish⟩,⟨(1,0),.start,.mark 3⟩,⟨(1,0),.mark 3,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old198_ok : Valid old198 := by decide +kernel

def old200 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,1),(1,0),(1,1)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.mark 2⟩,⟨(1,0),.mark 2,.finish⟩,⟨(1,1),.start,.mark 3⟩,⟨(1,1),.mark 3,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old200_ok : Valid old200 := by decide +kernel

def old202 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,1),(1,0),(1,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.mark 2⟩,⟨(1,0),.mark 2,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.mark 3⟩,⟨(1,2),.mark 3,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old202_ok : Valid old202 := by decide +kernel

def old205 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,1),(1,0),(2,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.mark 2⟩,⟨(1,0),.mark 2,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.mark 3⟩,⟨(2,2),.mark 3,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old205_ok : Valid old205 := by decide +kernel

def old207 : Cut .K33 4 13 where
  carrier := fun i => ([(0,0),(0,1),(1,2),(2,2)] : List (Kind.K33.Edge)).getD i.val ((0,0))
  segment := fun i => ([⟨(0,0),.start,.mark 0⟩,⟨(0,0),.mark 0,.finish⟩,⟨(0,1),.start,.mark 1⟩,⟨(0,1),.mark 1,.finish⟩,⟨(0,2),.start,.finish⟩,⟨(1,0),.start,.finish⟩,⟨(1,1),.start,.finish⟩,⟨(1,2),.start,.mark 2⟩,⟨(1,2),.mark 2,.finish⟩,⟨(2,0),.start,.finish⟩,⟨(2,1),.start,.finish⟩,⟨(2,2),.start,.mark 3⟩,⟨(2,2),.mark 3,.finish⟩] : List (Segment .K33 4)).getD i.val (⟨(0,0),.start,.mark 0⟩)
theorem old207_ok : Valid old207 := by decide +kernel

def old254 : Cut .K5 0 10 where
  carrier := Fin.elim0
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 0)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.finish⟩)
theorem old254_ok : Valid old254 := by decide +kernel

def old257 : Cut .K5 1 11 where
  carrier := fun i => ([⟨(0,1),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 1)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old257_ok : Valid old257 := by decide +kernel

def old269 : Cut .K5 2 12 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 2)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old269_ok : Valid old269 := by decide +kernel

def old281 : Cut .K5 2 12 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 2)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old281_ok : Valid old281 := by decide +kernel

def old301 : Cut .K5 2 12 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 1⟩,⟨⟨(2,3),by decide⟩,.mark 1,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 2)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old301_ok : Valid old301 := by decide +kernel

def old314 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,1),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.mark 2⟩,⟨⟨(0,1),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old314_ok : Valid old314 := by decide +kernel

def old321 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old321_ok : Valid old321 := by decide +kernel

def old336 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 2⟩,⟨⟨(2,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old336_ok : Valid old336 := by decide +kernel

def old345 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.mark 2⟩,⟨⟨(0,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old345_ok : Valid old345 := by decide +kernel

def old351 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.mark 2⟩,⟨⟨(1,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old351_ok : Valid old351 := by decide +kernel

def old354 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.mark 2⟩,⟨⟨(1,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old354_ok : Valid old354 := by decide +kernel

def old364 : Cut .K5 3 13 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(3,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.mark 2⟩,⟨⟨(3,4),by decide⟩,.mark 2,.finish⟩] : List (Segment .K5 3)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old364_ok : Valid old364 := by decide +kernel

def old373 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,1),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.mark 2⟩,⟨⟨(0,1),by decide⟩,.mark 2,.mark 3⟩,⟨⟨(0,1),by decide⟩,.mark 3,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old373_ok : Valid old373 := by decide +kernel

def old376 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.mark 2⟩,⟨⟨(0,1),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 3⟩,⟨⟨(0,2),by decide⟩,.mark 3,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old376_ok : Valid old376 := by decide +kernel

def old379 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.mark 2⟩,⟨⟨(0,1),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 3⟩,⟨⟨(2,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old379_ok : Valid old379 := by decide +kernel

def old381 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.mark 3⟩,⟨⟨(0,2),by decide⟩,.mark 3,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old381_ok : Valid old381 := by decide +kernel

def old384 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.mark 3⟩,⟨⟨(0,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old384_ok : Valid old384 := by decide +kernel

def old387 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.mark 3⟩,⟨⟨(1,2),by decide⟩,.mark 3,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old387_ok : Valid old387 := by decide +kernel

def old389 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.mark 3⟩,⟨⟨(1,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old389_ok : Valid old389 := by decide +kernel

def old392 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 3⟩,⟨⟨(2,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old392_ok : Valid old392 := by decide +kernel

def old395 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(3,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 2⟩,⟨⟨(0,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.mark 3⟩,⟨⟨(3,4),by decide⟩,.mark 3,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old395_ok : Valid old395 := by decide +kernel

def old398 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(2,3),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 2⟩,⟨⟨(2,3),by decide⟩,.mark 2,.mark 3⟩,⟨⟨(2,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old398_ok : Valid old398 := by decide +kernel

def old401 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,1),by decide⟩,⟨(2,3),by decide⟩,⟨(2,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.mark 1⟩,⟨⟨(0,1),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 2⟩,⟨⟨(2,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.mark 3⟩,⟨⟨(2,4),by decide⟩,.mark 3,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old401_ok : Valid old401 := by decide +kernel

def old402 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,⟨(0,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.mark 2⟩,⟨⟨(0,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.mark 3⟩,⟨⟨(0,4),by decide⟩,.mark 3,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old402_ok : Valid old402 := by decide +kernel

def old403 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,2),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.mark 2⟩,⟨⟨(0,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.mark 3⟩,⟨⟨(1,2),by decide⟩,.mark 3,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old403_ok : Valid old403 := by decide +kernel

def old405 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.mark 2⟩,⟨⟨(0,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.mark 3⟩,⟨⟨(1,4),by decide⟩,.mark 3,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old405_ok : Valid old405 := by decide +kernel

def old407 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(3,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.mark 2⟩,⟨⟨(1,2),by decide⟩,.mark 2,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.mark 3⟩,⟨⟨(3,4),by decide⟩,.mark 3,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old407_ok : Valid old407 := by decide +kernel

def old408 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.mark 2⟩,⟨⟨(1,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.mark 3⟩,⟨⟨(2,3),by decide⟩,.mark 3,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old408_ok : Valid old408 := by decide +kernel

def old410 : Cut .K5 4 14 where
  carrier := fun i => ([⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,4),by decide⟩] : List (Kind.K5.Edge)).getD i.val (⟨(0,1),by decide⟩)
  segment := fun i => ([⟨⟨(0,1),by decide⟩,.start,.mark 0⟩,⟨⟨(0,1),by decide⟩,.mark 0,.finish⟩,⟨⟨(0,2),by decide⟩,.start,.mark 1⟩,⟨⟨(0,2),by decide⟩,.mark 1,.finish⟩,⟨⟨(0,3),by decide⟩,.start,.finish⟩,⟨⟨(0,4),by decide⟩,.start,.finish⟩,⟨⟨(1,2),by decide⟩,.start,.finish⟩,⟨⟨(1,3),by decide⟩,.start,.mark 2⟩,⟨⟨(1,3),by decide⟩,.mark 2,.finish⟩,⟨⟨(1,4),by decide⟩,.start,.finish⟩,⟨⟨(2,3),by decide⟩,.start,.finish⟩,⟨⟨(2,4),by decide⟩,.start,.mark 3⟩,⟨⟨(2,4),by decide⟩,.mark 3,.finish⟩,⟨⟨(3,4),by decide⟩,.start,.finish⟩] : List (Segment .K5 4)).getD i.val (⟨⟨(0,1),by decide⟩,.start,.mark 0⟩)
theorem old410_ok : Valid old410 := by decide +kernel

end Kuratowski.FiniteWitness.Bank
