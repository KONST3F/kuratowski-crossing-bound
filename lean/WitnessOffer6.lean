import WitnessPass
import WitnessBank

/-! Indexed two-path proposals. Every row points to an independently
checked replacement. The numerical lookup merely proposes an orientation;
the later alignment proof is mandatory for every use. -/
namespace Kuratowski.OnePart.Pass
open FiniteWitness Bank
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def proposal4 : Row .K33 :=
  ⟨0,9,old4,four (.inl (.inl 0)) (.inl (.inr 0)) (.inl (.inl 0)) (.inl (.inr 1)),
    Fin.elim0,by decide +kernel,menu4⟩

def proposal5 : Row .K33 :=
  ⟨0,9,old4,four (.inl (.inl 0)) (.inl (.inr 0)) (.inl (.inl 1)) (.inl (.inr 1)),
    Fin.elim0,by decide +kernel,menu5⟩

def proposal10 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inl 1)) (.inl (.inr 1)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu10⟩

def proposal12 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inr 0)) (.inl (.inl 1)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu12⟩

def proposal13 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inr 1)) (.inl (.inl 0)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu13⟩

def proposal14 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inr 1)) (.inl (.inl 1)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu14⟩

def proposal15 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inr 1)) (.inl (.inr 0)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu15⟩

def proposal17 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inl (.inr 1)) (.inl (.inr 2)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu17⟩

def proposal19 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 1)) (.inl (.inr 1)),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu19⟩

def proposal20 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 1)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu20⟩

def proposal21 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 0)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu21⟩

def proposal23 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 1)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu23⟩

def proposal26 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 1)) (.inl (.inr 1)) (.inl (.inl 1)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu26⟩

def proposal27 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 1)) (.inl (.inr 1)) (.inl (.inl 2)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu27⟩

def proposal28 : Row .K33 :=
  ⟨1,10,old10,four (.inl (.inl 1)) (.inr 0) (.inl (.inl 2)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu28⟩

def proposal32 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inl (.inr 1)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu32⟩

def proposal34 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu34⟩

def proposal35 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 0)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu35⟩

def proposal36 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu36⟩

def proposal37 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu37⟩

def proposal38 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 1) (.inl (.inl 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu38⟩

def proposal39 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 1) (.inl (.inr 0)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu39⟩

def proposal40 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 0)) (.inr 1) (.inl (.inr 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu40⟩

def proposal43 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inl (.inr 1)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu43⟩

def proposal45 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inr 0) (.inl (.inl 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu45⟩

def proposal46 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu46⟩

def proposal47 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu47⟩

def proposal48 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inr 1) (.inl (.inr 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu48⟩

def proposal49 : Row .K33 :=
  ⟨2,11,old32,four (.inl (.inl 1)) (.inr 1) (.inr 0) (.inr 1),
    fun i => ([2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu49⟩

def proposal50 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inl (.inl 1)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu50⟩

def proposal51 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inl (.inr 0)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu51⟩

def proposal52 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inl (.inr 2)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu52⟩

def proposal53 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 0)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu53⟩

def proposal54 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu54⟩

def proposal56 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu56⟩

def proposal57 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu57⟩

def proposal58 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 0)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu58⟩

def proposal60 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inl (.inr 0)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu60⟩

def proposal61 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inl (.inr 2)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu61⟩

def proposal62 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inl (.inl 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu62⟩

def proposal63 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inl (.inl 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu63⟩

def proposal64 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inl (.inr 0)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu64⟩

def proposal65 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu65⟩

def proposal66 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inl (.inr 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu66⟩

def proposal67 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inl 1)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu67⟩

def proposal71 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu71⟩

def proposal72 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 0) (.inl (.inr 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu72⟩

def proposal73 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu73⟩

def proposal74 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 1) (.inl (.inr 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu74⟩

def proposal75 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 1) (.inl (.inr 2)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu75⟩

def proposal76 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 0)) (.inr 1) (.inr 0) (.inr 1),
    fun i => ([2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu76⟩

def proposal78 : Row .K33 :=
  ⟨2,11,old50,four (.inl (.inr 2)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu78⟩

def proposal79 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inl (.inl 1)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu79⟩

def proposal80 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inl (.inl 2)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu80⟩

def proposal81 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inl (.inr 0)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu81⟩

def proposal82 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inl (.inr 1)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu82⟩

def proposal83 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inl (.inr 2)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu83⟩

def proposal84 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 0)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu84⟩

def proposal85 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu85⟩

def proposal86 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inl 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu86⟩

def proposal87 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 0)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu87⟩

def proposal88 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 1)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu88⟩

def proposal89 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inl (.inr 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu89⟩

def proposal90 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu90⟩

def proposal91 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 1) (.inl (.inl 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu91⟩

def proposal92 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 1) (.inl (.inl 2)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu92⟩

def proposal93 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 1) (.inl (.inr 1)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu93⟩

def proposal94 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 0)) (.inr 1) (.inl (.inr 2)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu94⟩

def proposal96 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 2)) (.inl (.inr 2)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu96⟩

def proposal97 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 2)) (.inr 0) (.inl (.inl 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu97⟩

def proposal98 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 2)) (.inr 0) (.inl (.inr 2)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu98⟩

def proposal99 : Row .K33 :=
  ⟨2,11,old79,four (.inl (.inl 2)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu99⟩

def proposal100 : Row .K33 :=
  ⟨3,12,old100,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu100⟩

def proposal101 : Row .K33 :=
  ⟨3,12,old100,four (.inl (.inl 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu101⟩

def proposal103 : Row .K33 :=
  ⟨3,12,old100,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu103⟩

def proposal104 : Row .K33 :=
  ⟨3,12,old100,four (.inl (.inl 1)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu104⟩

def proposal105 : Row .K33 :=
  ⟨3,12,old100,four (.inl (.inl 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu105⟩

def proposal107 : Row .K33 :=
  ⟨3,12,old100,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu107⟩

def proposal108 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu108⟩

def proposal109 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu109⟩

def proposal110 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 0)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu110⟩

def proposal111 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu111⟩

def proposal112 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 1)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu112⟩

def proposal113 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inl 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu113⟩

def proposal114 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu114⟩

def proposal115 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu115⟩

def proposal117 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu117⟩

def proposal118 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 1)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu118⟩

def proposal119 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu119⟩

def proposal120 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 2)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu120⟩

def proposal121 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 2)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu121⟩

def proposal122 : Row .K33 :=
  ⟨3,12,old108,four (.inl (.inr 2)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu122⟩

def proposal123 : Row .K33 :=
  ⟨3,12,old108,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu123⟩

def proposal124 : Row .K33 :=
  ⟨3,12,old108,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu124⟩

def proposal125 : Row .K33 :=
  ⟨3,12,old108,four (.inr 0) (.inr 2) (.inr 1) (.inr 2),
    fun i => ([0,2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu125⟩

def proposal126 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu126⟩

def proposal127 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu127⟩

def proposal128 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 0)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu128⟩

def proposal129 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu129⟩

def proposal130 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 1)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu130⟩

def proposal131 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu131⟩

def proposal132 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 2)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu132⟩

def proposal133 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 2)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu133⟩

def proposal134 : Row .K33 :=
  ⟨3,12,old126,four (.inl (.inl 2)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu134⟩

def proposal135 : Row .K33 :=
  ⟨3,12,old126,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu135⟩

def proposal137 : Row .K33 :=
  ⟨3,12,old137,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu137⟩

def proposal138 : Row .K33 :=
  ⟨3,12,old137,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu138⟩

def proposal139 : Row .K33 :=
  ⟨3,12,old137,four (.inl (.inr 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu139⟩

def proposal140 : Row .K33 :=
  ⟨3,12,old137,four (.inl (.inr 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu140⟩

def proposal141 : Row .K33 :=
  ⟨3,12,old137,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu141⟩

def proposal142 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu142⟩

def proposal143 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu143⟩

def proposal144 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 0)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu144⟩

def proposal145 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu145⟩

def proposal146 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 1)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu146⟩

def proposal147 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu147⟩

def proposal148 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 2)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu148⟩

def proposal149 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 2)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu149⟩

def proposal150 : Row .K33 :=
  ⟨3,12,old142,four (.inl (.inl 2)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu150⟩

def proposal151 : Row .K33 :=
  ⟨3,12,old142,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu151⟩

def proposal152 : Row .K33 :=
  ⟨3,12,old142,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu152⟩

def proposal153 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu153⟩

def proposal154 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 0)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu154⟩

def proposal155 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 1)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu155⟩

def proposal156 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 1)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu156⟩

def proposal157 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 2)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu157⟩

def proposal158 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inl 2)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu158⟩

def proposal159 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inr 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu159⟩

def proposal160 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inr 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu160⟩

def proposal161 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inr 0)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu161⟩

def proposal162 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inr 2)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu162⟩

def proposal163 : Row .K33 :=
  ⟨3,12,old153,four (.inl (.inr 2)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu163⟩

def proposal164 : Row .K33 :=
  ⟨3,12,old153,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu164⟩

def proposal165 : Row .K33 :=
  ⟨3,12,old153,four (.inr 0) (.inr 2) (.inr 1) (.inr 2),
    fun i => ([0,2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu165⟩

def proposal166 : Row .K33 :=
  ⟨3,12,old166,four (.inl (.inl 0)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu166⟩

def proposal167 : Row .K33 :=
  ⟨3,12,old166,four (.inl (.inl 0)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu167⟩

def proposal168 : Row .K33 :=
  ⟨3,12,old166,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu168⟩

def proposal169 : Row .K33 :=
  ⟨4,13,old169,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu169⟩

def proposal170 : Row .K33 :=
  ⟨4,13,old169,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu170⟩

def proposal172 : Row .K33 :=
  ⟨4,13,old172,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu172⟩

def proposal173 : Row .K33 :=
  ⟨4,13,old172,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu173⟩

def proposal174 : Row .K33 :=
  ⟨4,13,old172,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu174⟩

def proposal175 : Row .K33 :=
  ⟨4,13,old175,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu175⟩

def proposal176 : Row .K33 :=
  ⟨4,13,old175,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu176⟩

def proposal177 : Row .K33 :=
  ⟨4,13,old177,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu177⟩

def proposal178 : Row .K33 :=
  ⟨4,13,old177,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu178⟩

def proposal179 : Row .K33 :=
  ⟨4,13,old177,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu179⟩

def proposal180 : Row .K33 :=
  ⟨4,13,old180,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu180⟩

def proposal181 : Row .K33 :=
  ⟨4,13,old180,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu181⟩

def proposal182 : Row .K33 :=
  ⟨4,13,old182,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu182⟩

def proposal183 : Row .K33 :=
  ⟨4,13,old182,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu183⟩

def proposal184 : Row .K33 :=
  ⟨4,13,old182,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu184⟩

def proposal185 : Row .K33 :=
  ⟨4,13,old185,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu185⟩

def proposal186 : Row .K33 :=
  ⟨4,13,old185,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu186⟩

def proposal187 : Row .K33 :=
  ⟨4,13,old185,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu187⟩

def proposal188 : Row .K33 :=
  ⟨4,13,old188,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu188⟩

def proposal189 : Row .K33 :=
  ⟨4,13,old188,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu189⟩

def proposal190 : Row .K33 :=
  ⟨4,13,old188,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu190⟩

def proposal191 : Row .K33 :=
  ⟨4,13,old191,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu191⟩

def proposal192 : Row .K33 :=
  ⟨4,13,old191,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu192⟩

def proposal193 : Row .K33 :=
  ⟨4,13,old191,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu193⟩

def proposal194 : Row .K33 :=
  ⟨4,13,old194,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu194⟩

def proposal195 : Row .K33 :=
  ⟨4,13,old194,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu195⟩

def proposal196 : Row .K33 :=
  ⟨4,13,old196,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu196⟩

def proposal197 : Row .K33 :=
  ⟨4,13,old196,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu197⟩

def proposal198 : Row .K33 :=
  ⟨4,13,old198,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu198⟩

def proposal199 : Row .K33 :=
  ⟨4,13,old198,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu199⟩

def proposal200 : Row .K33 :=
  ⟨4,13,old200,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu200⟩

def proposal201 : Row .K33 :=
  ⟨4,13,old200,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu201⟩

def proposal202 : Row .K33 :=
  ⟨4,13,old202,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu202⟩

def proposal203 : Row .K33 :=
  ⟨4,13,old202,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu203⟩

def proposal204 : Row .K33 :=
  ⟨4,13,old202,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu204⟩

def proposal205 : Row .K33 :=
  ⟨4,13,old205,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu205⟩

def proposal206 : Row .K33 :=
  ⟨4,13,old205,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu206⟩

def proposal207 : Row .K33 :=
  ⟨4,13,old207,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu207⟩

def proposal208 : Row .K33 :=
  ⟨4,13,old207,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu208⟩

def offer6 (n : ℕ) : Row .K33 :=
  (if n < 119 then 
    (if n < 67 then 
      (if n < 40 then 
        (if n < 23 then 
          (if n < 14 then 
            (if n < 10 then 
              (if n < 5 then 
                proposal4 else 
                proposal5) else 
              (if n < 12 then 
                proposal10 else 
                (if n < 13 then 
                  proposal12 else 
                  proposal13))) else 
            (if n < 19 then 
              (if n < 15 then 
                proposal14 else 
                (if n < 17 then 
                  proposal15 else 
                  proposal17)) else 
              (if n < 20 then 
                proposal19 else 
                (if n < 21 then 
                  proposal20 else 
                  proposal21)))) else 
          (if n < 34 then 
            (if n < 27 then 
              (if n < 26 then 
                proposal23 else 
                proposal26) else 
              (if n < 28 then 
                proposal27 else 
                (if n < 32 then 
                  proposal28 else 
                  proposal32))) else 
            (if n < 37 then 
              (if n < 35 then 
                proposal34 else 
                (if n < 36 then 
                  proposal35 else 
                  proposal36)) else 
              (if n < 38 then 
                proposal37 else 
                (if n < 39 then 
                  proposal38 else 
                  proposal39))))) else 
        (if n < 54 then 
          (if n < 48 then 
            (if n < 45 then 
              (if n < 43 then 
                proposal40 else 
                proposal43) else 
              (if n < 46 then 
                proposal45 else 
                (if n < 47 then 
                  proposal46 else 
                  proposal47))) else 
            (if n < 51 then 
              (if n < 49 then 
                proposal48 else 
                (if n < 50 then 
                  proposal49 else 
                  proposal50)) else 
              (if n < 52 then 
                proposal51 else 
                (if n < 53 then 
                  proposal52 else 
                  proposal53)))) else 
          (if n < 61 then 
            (if n < 57 then 
              (if n < 56 then 
                proposal54 else 
                proposal56) else 
              (if n < 58 then 
                proposal57 else 
                (if n < 60 then 
                  proposal58 else 
                  proposal60))) else 
            (if n < 64 then 
              (if n < 62 then 
                proposal61 else 
                (if n < 63 then 
                  proposal62 else 
                  proposal63)) else 
              (if n < 65 then 
                proposal64 else 
                (if n < 66 then 
                  proposal65 else 
                  proposal66)))))) else 
      (if n < 93 then 
        (if n < 82 then 
          (if n < 75 then 
            (if n < 72 then 
              (if n < 71 then 
                proposal67 else 
                proposal71) else 
              (if n < 73 then 
                proposal72 else 
                (if n < 74 then 
                  proposal73 else 
                  proposal74))) else 
            (if n < 79 then 
              (if n < 76 then 
                proposal75 else 
                (if n < 78 then 
                  proposal76 else 
                  proposal78)) else 
              (if n < 80 then 
                proposal79 else 
                (if n < 81 then 
                  proposal80 else 
                  proposal81)))) else 
          (if n < 87 then 
            (if n < 84 then 
              (if n < 83 then 
                proposal82 else 
                proposal83) else 
              (if n < 85 then 
                proposal84 else 
                (if n < 86 then 
                  proposal85 else 
                  proposal86))) else 
            (if n < 90 then 
              (if n < 88 then 
                proposal87 else 
                (if n < 89 then 
                  proposal88 else 
                  proposal89)) else 
              (if n < 91 then 
                proposal90 else 
                (if n < 92 then 
                  proposal91 else 
                  proposal92))))) else 
        (if n < 107 then 
          (if n < 99 then 
            (if n < 96 then 
              (if n < 94 then 
                proposal93 else 
                proposal94) else 
              (if n < 97 then 
                proposal96 else 
                (if n < 98 then 
                  proposal97 else 
                  proposal98))) else 
            (if n < 103 then 
              (if n < 100 then 
                proposal99 else 
                (if n < 101 then 
                  proposal100 else 
                  proposal101)) else 
              (if n < 104 then 
                proposal103 else 
                (if n < 105 then 
                  proposal104 else 
                  proposal105)))) else 
          (if n < 112 then 
            (if n < 109 then 
              (if n < 108 then 
                proposal107 else 
                proposal108) else 
              (if n < 110 then 
                proposal109 else 
                (if n < 111 then 
                  proposal110 else 
                  proposal111))) else 
            (if n < 115 then 
              (if n < 113 then 
                proposal112 else 
                (if n < 114 then 
                  proposal113 else 
                  proposal114)) else 
              (if n < 117 then 
                proposal115 else 
                (if n < 118 then 
                  proposal117 else 
                  proposal118))))))) else 
    (if n < 164 then 
      (if n < 142 then 
        (if n < 130 then 
          (if n < 124 then 
            (if n < 121 then 
              (if n < 120 then 
                proposal119 else 
                proposal120) else 
              (if n < 122 then 
                proposal121 else 
                (if n < 123 then 
                  proposal122 else 
                  proposal123))) else 
            (if n < 127 then 
              (if n < 125 then 
                proposal124 else 
                (if n < 126 then 
                  proposal125 else 
                  proposal126)) else 
              (if n < 128 then 
                proposal127 else 
                (if n < 129 then 
                  proposal128 else 
                  proposal129)))) else 
          (if n < 135 then 
            (if n < 132 then 
              (if n < 131 then 
                proposal130 else 
                proposal131) else 
              (if n < 133 then 
                proposal132 else 
                (if n < 134 then 
                  proposal133 else 
                  proposal134))) else 
            (if n < 139 then 
              (if n < 137 then 
                proposal135 else 
                (if n < 138 then 
                  proposal137 else 
                  proposal138)) else 
              (if n < 140 then 
                proposal139 else 
                (if n < 141 then 
                  proposal140 else 
                  proposal141))))) else 
        (if n < 153 then 
          (if n < 147 then 
            (if n < 144 then 
              (if n < 143 then 
                proposal142 else 
                proposal143) else 
              (if n < 145 then 
                proposal144 else 
                (if n < 146 then 
                  proposal145 else 
                  proposal146))) else 
            (if n < 150 then 
              (if n < 148 then 
                proposal147 else 
                (if n < 149 then 
                  proposal148 else 
                  proposal149)) else 
              (if n < 151 then 
                proposal150 else 
                (if n < 152 then 
                  proposal151 else 
                  proposal152)))) else 
          (if n < 158 then 
            (if n < 155 then 
              (if n < 154 then 
                proposal153 else 
                proposal154) else 
              (if n < 156 then 
                proposal155 else 
                (if n < 157 then 
                  proposal156 else 
                  proposal157))) else 
            (if n < 161 then 
              (if n < 159 then 
                proposal158 else 
                (if n < 160 then 
                  proposal159 else 
                  proposal160)) else 
              (if n < 162 then 
                proposal161 else 
                (if n < 163 then 
                  proposal162 else 
                  proposal163)))))) else 
      (if n < 187 then 
        (if n < 176 then 
          (if n < 169 then 
            (if n < 166 then 
              (if n < 165 then 
                proposal164 else 
                proposal165) else 
              (if n < 167 then 
                proposal166 else 
                (if n < 168 then 
                  proposal167 else 
                  proposal168))) else 
            (if n < 173 then 
              (if n < 170 then 
                proposal169 else 
                (if n < 172 then 
                  proposal170 else 
                  proposal172)) else 
              (if n < 174 then 
                proposal173 else 
                (if n < 175 then 
                  proposal174 else 
                  proposal175)))) else 
          (if n < 181 then 
            (if n < 178 then 
              (if n < 177 then 
                proposal176 else 
                proposal177) else 
              (if n < 179 then 
                proposal178 else 
                (if n < 180 then 
                  proposal179 else 
                  proposal180))) else 
            (if n < 184 then 
              (if n < 182 then 
                proposal181 else 
                (if n < 183 then 
                  proposal182 else 
                  proposal183)) else 
              (if n < 185 then 
                proposal184 else 
                (if n < 186 then 
                  proposal185 else 
                  proposal186))))) else 
        (if n < 198 then 
          (if n < 192 then 
            (if n < 189 then 
              (if n < 188 then 
                proposal187 else 
                proposal188) else 
              (if n < 190 then 
                proposal189 else 
                (if n < 191 then 
                  proposal190 else 
                  proposal191))) else 
            (if n < 195 then 
              (if n < 193 then 
                proposal192 else 
                (if n < 194 then 
                  proposal193 else 
                  proposal194)) else 
              (if n < 196 then 
                proposal195 else 
                (if n < 197 then 
                  proposal196 else 
                  proposal197)))) else 
          (if n < 203 then 
            (if n < 200 then 
              (if n < 199 then 
                proposal198 else 
                proposal199) else 
              (if n < 201 then 
                proposal200 else 
                (if n < 202 then 
                  proposal201 else 
                  proposal202))) else 
            (if n < 206 then 
              (if n < 204 then 
                proposal203 else 
                (if n < 205 then 
                  proposal204 else 
                  proposal205)) else 
              (if n < 207 then 
                proposal206 else 
                (if n < 208 then 
                  proposal207 else 
                  proposal208))))))))

private def permOfMaps {n : ℕ} (f g : Fin n → Fin n)
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : Equiv.Perm (Fin n) :=
  ⟨f,g,hl,hr⟩

private def p3x0 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([0,1,2] : List (Fin 3)).getD i.val (0)) (fun i => ([0,1,2] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p3x1 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([0,2,1] : List (Fin 3)).getD i.val (0)) (fun i => ([0,2,1] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p3x2 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([1,0,2] : List (Fin 3)).getD i.val (0)) (fun i => ([1,0,2] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p3x3 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([1,2,0] : List (Fin 3)).getD i.val (0)) (fun i => ([2,0,1] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p3x4 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([2,0,1] : List (Fin 3)).getD i.val (0)) (fun i => ([1,2,0] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p3x5 : Equiv.Perm (Fin 3) :=
  permOfMaps (fun i => ([2,1,0] : List (Fin 3)).getD i.val (0)) (fun i => ([2,1,0] : List (Fin 3)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

def relabel6 (n : ℕ) : Aut .K33 :=
  (if n < 36 then 
    (if n < 18 then 
      (if n < 9 then 
        (if n < 4 then 
          (if n < 2 then 
            (if n < 1 then 
              Aut.six p3x0 p3x0 false else 
              Aut.six p3x0 p3x1 false) else 
            (if n < 3 then 
              Aut.six p3x0 p3x2 false else 
              Aut.six p3x0 p3x3 false)) else 
          (if n < 6 then 
            (if n < 5 then 
              Aut.six p3x0 p3x4 false else 
              Aut.six p3x0 p3x5 false) else 
            (if n < 7 then 
              Aut.six p3x1 p3x0 false else 
              (if n < 8 then 
                Aut.six p3x1 p3x1 false else 
                Aut.six p3x1 p3x2 false)))) else 
        (if n < 13 then 
          (if n < 11 then 
            (if n < 10 then 
              Aut.six p3x1 p3x3 false else 
              Aut.six p3x1 p3x4 false) else 
            (if n < 12 then 
              Aut.six p3x1 p3x5 false else 
              Aut.six p3x2 p3x0 false)) else 
          (if n < 15 then 
            (if n < 14 then 
              Aut.six p3x2 p3x1 false else 
              Aut.six p3x2 p3x2 false) else 
            (if n < 16 then 
              Aut.six p3x2 p3x3 false else 
              (if n < 17 then 
                Aut.six p3x2 p3x4 false else 
                Aut.six p3x2 p3x5 false))))) else 
      (if n < 27 then 
        (if n < 22 then 
          (if n < 20 then 
            (if n < 19 then 
              Aut.six p3x3 p3x0 false else 
              Aut.six p3x3 p3x1 false) else 
            (if n < 21 then 
              Aut.six p3x3 p3x2 false else 
              Aut.six p3x3 p3x3 false)) else 
          (if n < 24 then 
            (if n < 23 then 
              Aut.six p3x3 p3x4 false else 
              Aut.six p3x3 p3x5 false) else 
            (if n < 25 then 
              Aut.six p3x4 p3x0 false else 
              (if n < 26 then 
                Aut.six p3x4 p3x1 false else 
                Aut.six p3x4 p3x2 false)))) else 
        (if n < 31 then 
          (if n < 29 then 
            (if n < 28 then 
              Aut.six p3x4 p3x3 false else 
              Aut.six p3x4 p3x4 false) else 
            (if n < 30 then 
              Aut.six p3x4 p3x5 false else 
              Aut.six p3x5 p3x0 false)) else 
          (if n < 33 then 
            (if n < 32 then 
              Aut.six p3x5 p3x1 false else 
              Aut.six p3x5 p3x2 false) else 
            (if n < 34 then 
              Aut.six p3x5 p3x3 false else 
              (if n < 35 then 
                Aut.six p3x5 p3x4 false else 
                Aut.six p3x5 p3x5 false)))))) else 
    (if n < 54 then 
      (if n < 45 then 
        (if n < 40 then 
          (if n < 38 then 
            (if n < 37 then 
              Aut.six p3x0 p3x0 true else 
              Aut.six p3x0 p3x1 true) else 
            (if n < 39 then 
              Aut.six p3x0 p3x2 true else 
              Aut.six p3x0 p3x3 true)) else 
          (if n < 42 then 
            (if n < 41 then 
              Aut.six p3x0 p3x4 true else 
              Aut.six p3x0 p3x5 true) else 
            (if n < 43 then 
              Aut.six p3x1 p3x0 true else 
              (if n < 44 then 
                Aut.six p3x1 p3x1 true else 
                Aut.six p3x1 p3x2 true)))) else 
        (if n < 49 then 
          (if n < 47 then 
            (if n < 46 then 
              Aut.six p3x1 p3x3 true else 
              Aut.six p3x1 p3x4 true) else 
            (if n < 48 then 
              Aut.six p3x1 p3x5 true else 
              Aut.six p3x2 p3x0 true)) else 
          (if n < 51 then 
            (if n < 50 then 
              Aut.six p3x2 p3x1 true else 
              Aut.six p3x2 p3x2 true) else 
            (if n < 52 then 
              Aut.six p3x2 p3x3 true else 
              (if n < 53 then 
                Aut.six p3x2 p3x4 true else 
                Aut.six p3x2 p3x5 true))))) else 
      (if n < 63 then 
        (if n < 58 then 
          (if n < 56 then 
            (if n < 55 then 
              Aut.six p3x3 p3x0 true else 
              Aut.six p3x3 p3x1 true) else 
            (if n < 57 then 
              Aut.six p3x3 p3x2 true else 
              Aut.six p3x3 p3x3 true)) else 
          (if n < 60 then 
            (if n < 59 then 
              Aut.six p3x3 p3x4 true else 
              Aut.six p3x3 p3x5 true) else 
            (if n < 61 then 
              Aut.six p3x4 p3x0 true else 
              (if n < 62 then 
                Aut.six p3x4 p3x1 true else 
                Aut.six p3x4 p3x2 true)))) else 
        (if n < 67 then 
          (if n < 65 then 
            (if n < 64 then 
              Aut.six p3x4 p3x3 true else 
              Aut.six p3x4 p3x4 true) else 
            (if n < 66 then 
              Aut.six p3x4 p3x5 true else 
              Aut.six p3x5 p3x0 true)) else 
          (if n < 69 then 
            (if n < 68 then 
              Aut.six p3x5 p3x1 true else 
              Aut.six p3x5 p3x2 true) else 
            (if n < 70 then 
              Aut.six p3x5 p3x3 true else 
              (if n < 71 then 
                Aut.six p3x5 p3x4 true else 
                Aut.six p3x5 p3x5 true)))))))

end
end Kuratowski.OnePart.Pass
