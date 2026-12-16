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

def proposal254 : Row .K5 :=
  ⟨0,10,old254,four (.inl (0 : Fin 5)) (.inl (1 : Fin 5)) (.inl (0 : Fin 5)) (.inl (2 : Fin 5)),
    Fin.elim0,by decide +kernel,menu254⟩

def proposal255 : Row .K5 :=
  ⟨0,10,old254,four (.inl (0 : Fin 5)) (.inl (1 : Fin 5)) (.inl (2 : Fin 5)) (.inl (3 : Fin 5)),
    Fin.elim0,by decide +kernel,menu255⟩

def proposal257 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inl (1 : Fin 5)) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu257⟩

def proposal258 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inl (2 : Fin 5)) (.inl (0 : Fin 5)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu258⟩

def proposal259 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inl (2 : Fin 5)) (.inl (1 : Fin 5)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu259⟩

def proposal261 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inl (2 : Fin 5)) (.inl (3 : Fin 5)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu261⟩

def proposal262 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inr 0) (.inl (1 : Fin 5)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu262⟩

def proposal263 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inl (3 : Fin 5)),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu263⟩

def proposal264 : Row .K5 :=
  ⟨1,11,old257,four (.inl (0 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu264⟩

def proposal265 : Row .K5 :=
  ⟨1,11,old257,four (.inl (2 : Fin 5)) (.inl (3 : Fin 5)) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu265⟩

def proposal267 : Row .K5 :=
  ⟨1,11,old257,four (.inl (2 : Fin 5)) (.inr 0) (.inl (3 : Fin 5)) (.inr 0),
    fun i => ([1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu267⟩

def proposal269 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inl (2 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu269⟩

def proposal271 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inr 0) (.inl (1 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu271⟩

def proposal272 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu272⟩

def proposal273 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu273⟩

def proposal274 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inr 1) (.inl (1 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu274⟩

def proposal275 : Row .K5 :=
  ⟨2,12,old269,four (.inl (0 : Fin 5)) (.inr 1) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu275⟩

def proposal277 : Row .K5 :=
  ⟨2,12,old269,four (.inl (2 : Fin 5)) (.inl (3 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu277⟩

def proposal279 : Row .K5 :=
  ⟨2,12,old269,four (.inl (2 : Fin 5)) (.inr 0) (.inl (3 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu279⟩

def proposal280 : Row .K5 :=
  ⟨2,12,old269,four (.inl (2 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu280⟩

def proposal281 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inl (1 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu281⟩

def proposal282 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inl (3 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu282⟩

def proposal283 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inr 0) (.inl (0 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu283⟩

def proposal285 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu285⟩

def proposal286 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inr 0) (.inl (3 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu286⟩

def proposal287 : Row .K5 :=
  ⟨2,12,old281,four (.inl (0 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu287⟩

def proposal289 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inl (3 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu289⟩

def proposal291 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu291⟩

def proposal292 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 0) (.inl (3 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu292⟩

def proposal293 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu293⟩

def proposal294 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 1) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu294⟩

def proposal295 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 1) (.inl (3 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu295⟩

def proposal296 : Row .K5 :=
  ⟨2,12,old281,four (.inl (1 : Fin 5)) (.inr 1) (.inr 0) (.inr 1),
    fun i => ([2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu296⟩

def proposal298 : Row .K5 :=
  ⟨2,12,old281,four (.inl (3 : Fin 5)) (.inr 0) (.inl (3 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu298⟩

def proposal299 : Row .K5 :=
  ⟨2,12,old281,four (.inl (3 : Fin 5)) (.inr 0) (.inl (4 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu299⟩

def proposal300 : Row .K5 :=
  ⟨2,12,old281,four (.inl (3 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu300⟩

def proposal301 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inl (1 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu301⟩

def proposal302 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inl (2 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu302⟩

def proposal303 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inl (4 : Fin 5)) (.inr 0) (.inr 1),
    fun i => ([2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu303⟩

def proposal304 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 0) (.inl (0 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu304⟩

def proposal305 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 0) (.inl (1 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu305⟩

def proposal306 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 0) (.inl (2 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu306⟩

def proposal308 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu308⟩

def proposal309 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 1) (.inl (2 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu309⟩

def proposal310 : Row .K5 :=
  ⟨2,12,old301,four (.inl (0 : Fin 5)) (.inr 1) (.inl (4 : Fin 5)) (.inr 0),
    fun i => ([3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu310⟩

def proposal312 : Row .K5 :=
  ⟨2,12,old301,four (.inl (4 : Fin 5)) (.inr 0) (.inl (4 : Fin 5)) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu312⟩

def proposal313 : Row .K5 :=
  ⟨2,12,old301,four (.inl (4 : Fin 5)) (.inr 0) (.inr 0) (.inr 1),
    fun i => ([1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu313⟩

def proposal314 : Row .K5 :=
  ⟨3,13,old314,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu314⟩

def proposal315 : Row .K5 :=
  ⟨3,13,old314,four (.inl (0 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu315⟩

def proposal317 : Row .K5 :=
  ⟨3,13,old314,four (.inl (2 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu317⟩

def proposal318 : Row .K5 :=
  ⟨3,13,old314,four (.inl (2 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu318⟩

def proposal320 : Row .K5 :=
  ⟨3,13,old314,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu320⟩

def proposal321 : Row .K5 :=
  ⟨3,13,old321,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu321⟩

def proposal322 : Row .K5 :=
  ⟨3,13,old321,four (.inl (0 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu322⟩

def proposal323 : Row .K5 :=
  ⟨3,13,old321,four (.inl (0 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu323⟩

def proposal324 : Row .K5 :=
  ⟨3,13,old321,four (.inl (1 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu324⟩

def proposal325 : Row .K5 :=
  ⟨3,13,old321,four (.inl (1 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu325⟩

def proposal327 : Row .K5 :=
  ⟨3,13,old321,four (.inl (2 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu327⟩

def proposal328 : Row .K5 :=
  ⟨3,13,old321,four (.inl (2 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu328⟩

def proposal329 : Row .K5 :=
  ⟨3,13,old321,four (.inl (2 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu329⟩

def proposal330 : Row .K5 :=
  ⟨3,13,old321,four (.inl (3 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu330⟩

def proposal331 : Row .K5 :=
  ⟨3,13,old321,four (.inl (3 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu331⟩

def proposal332 : Row .K5 :=
  ⟨3,13,old321,four (.inl (3 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu332⟩

def proposal333 : Row .K5 :=
  ⟨3,13,old321,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu333⟩

def proposal334 : Row .K5 :=
  ⟨3,13,old321,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu334⟩

def proposal335 : Row .K5 :=
  ⟨3,13,old321,four (.inr 0) (.inr 2) (.inr 1) (.inr 2),
    fun i => ([0,2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu335⟩

def proposal336 : Row .K5 :=
  ⟨3,13,old336,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu336⟩

def proposal337 : Row .K5 :=
  ⟨3,13,old336,four (.inl (0 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu337⟩

def proposal338 : Row .K5 :=
  ⟨3,13,old336,four (.inl (0 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu338⟩

def proposal339 : Row .K5 :=
  ⟨3,13,old336,four (.inl (2 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu339⟩

def proposal340 : Row .K5 :=
  ⟨3,13,old336,four (.inl (2 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu340⟩

def proposal341 : Row .K5 :=
  ⟨3,13,old336,four (.inl (4 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu341⟩

def proposal343 : Row .K5 :=
  ⟨3,13,old336,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu343⟩

def proposal345 : Row .K5 :=
  ⟨3,13,old345,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu345⟩

def proposal346 : Row .K5 :=
  ⟨3,13,old345,four (.inl (1 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu346⟩

def proposal347 : Row .K5 :=
  ⟨3,13,old345,four (.inl (1 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu347⟩

def proposal348 : Row .K5 :=
  ⟨3,13,old345,four (.inl (4 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu348⟩

def proposal349 : Row .K5 :=
  ⟨3,13,old345,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu349⟩

def proposal351 : Row .K5 :=
  ⟨3,13,old351,four (.inl (0 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu351⟩

def proposal352 : Row .K5 :=
  ⟨3,13,old351,four (.inl (3 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu352⟩

def proposal353 : Row .K5 :=
  ⟨3,13,old351,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu353⟩

def proposal354 : Row .K5 :=
  ⟨3,13,old354,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu354⟩

def proposal355 : Row .K5 :=
  ⟨3,13,old354,four (.inl (0 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu355⟩

def proposal356 : Row .K5 :=
  ⟨3,13,old354,four (.inl (0 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu356⟩

def proposal357 : Row .K5 :=
  ⟨3,13,old354,four (.inl (2 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu357⟩

def proposal358 : Row .K5 :=
  ⟨3,13,old354,four (.inl (2 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu358⟩

def proposal359 : Row .K5 :=
  ⟨3,13,old354,four (.inl (2 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu359⟩

def proposal360 : Row .K5 :=
  ⟨3,13,old354,four (.inl (4 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu360⟩

def proposal361 : Row .K5 :=
  ⟨3,13,old354,four (.inl (4 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu361⟩

def proposal362 : Row .K5 :=
  ⟨3,13,old354,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu362⟩

def proposal363 : Row .K5 :=
  ⟨3,13,old354,four (.inr 0) (.inr 1) (.inr 1) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu363⟩

def proposal364 : Row .K5 :=
  ⟨3,13,old364,four (.inl (0 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu364⟩

def proposal365 : Row .K5 :=
  ⟨3,13,old364,four (.inl (0 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu365⟩

def proposal366 : Row .K5 :=
  ⟨3,13,old364,four (.inl (1 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu366⟩

def proposal367 : Row .K5 :=
  ⟨3,13,old364,four (.inl (1 : Fin 5)) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu367⟩

def proposal368 : Row .K5 :=
  ⟨3,13,old364,four (.inl (1 : Fin 5)) (.inr 2) (.inr 0) (.inr 1),
    fun i => ([2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu368⟩

def proposal369 : Row .K5 :=
  ⟨3,13,old364,four (.inl (3 : Fin 5)) (.inr 0) (.inr 1) (.inr 2),
    fun i => ([1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu369⟩

def proposal371 : Row .K5 :=
  ⟨3,13,old364,four (.inr 0) (.inr 1) (.inr 0) (.inr 2),
    fun i => ([0,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu371⟩

def proposal372 : Row .K5 :=
  ⟨3,13,old364,four (.inr 0) (.inr 2) (.inr 1) (.inr 2),
    fun i => ([0,2,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu372⟩

def proposal373 : Row .K5 :=
  ⟨4,14,old373,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu373⟩

def proposal374 : Row .K5 :=
  ⟨4,14,old373,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu374⟩

def proposal376 : Row .K5 :=
  ⟨4,14,old376,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu376⟩

def proposal377 : Row .K5 :=
  ⟨4,14,old376,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu377⟩

def proposal378 : Row .K5 :=
  ⟨4,14,old376,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu378⟩

def proposal379 : Row .K5 :=
  ⟨4,14,old379,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu379⟩

def proposal380 : Row .K5 :=
  ⟨4,14,old379,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu380⟩

def proposal381 : Row .K5 :=
  ⟨4,14,old381,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu381⟩

def proposal382 : Row .K5 :=
  ⟨4,14,old381,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu382⟩

def proposal383 : Row .K5 :=
  ⟨4,14,old381,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu383⟩

def proposal384 : Row .K5 :=
  ⟨4,14,old384,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu384⟩

def proposal385 : Row .K5 :=
  ⟨4,14,old384,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu385⟩

def proposal387 : Row .K5 :=
  ⟨4,14,old387,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu387⟩

def proposal388 : Row .K5 :=
  ⟨4,14,old387,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu388⟩

def proposal389 : Row .K5 :=
  ⟨4,14,old389,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu389⟩

def proposal390 : Row .K5 :=
  ⟨4,14,old389,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu390⟩

def proposal391 : Row .K5 :=
  ⟨4,14,old389,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu391⟩

def proposal392 : Row .K5 :=
  ⟨4,14,old392,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu392⟩

def proposal393 : Row .K5 :=
  ⟨4,14,old392,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu393⟩

def proposal394 : Row .K5 :=
  ⟨4,14,old392,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu394⟩

def proposal395 : Row .K5 :=
  ⟨4,14,old395,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu395⟩

def proposal396 : Row .K5 :=
  ⟨4,14,old395,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu396⟩

def proposal397 : Row .K5 :=
  ⟨4,14,old395,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu397⟩

def proposal398 : Row .K5 :=
  ⟨4,14,old398,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu398⟩

def proposal399 : Row .K5 :=
  ⟨4,14,old398,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu399⟩

def proposal401 : Row .K5 :=
  ⟨4,14,old401,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu401⟩

def proposal402 : Row .K5 :=
  ⟨4,14,old402,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu402⟩

def proposal403 : Row .K5 :=
  ⟨4,14,old403,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu403⟩

def proposal404 : Row .K5 :=
  ⟨4,14,old403,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu404⟩

def proposal405 : Row .K5 :=
  ⟨4,14,old405,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu405⟩

def proposal406 : Row .K5 :=
  ⟨4,14,old405,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu406⟩

def proposal407 : Row .K5 :=
  ⟨4,14,old407,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu407⟩

def proposal408 : Row .K5 :=
  ⟨4,14,old408,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu408⟩

def proposal409 : Row .K5 :=
  ⟨4,14,old408,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu409⟩

def proposal410 : Row .K5 :=
  ⟨4,14,old410,four (.inr 0) (.inr 1) (.inr 2) (.inr 3),
    fun i => ([0,1,2,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu410⟩

def proposal411 : Row .K5 :=
  ⟨4,14,old410,four (.inr 0) (.inr 2) (.inr 1) (.inr 3),
    fun i => ([0,2,1,3] : List (Fin 4)).getD i.val (0),by decide +kernel,menu411⟩

def proposal412 : Row .K5 :=
  ⟨4,14,old410,four (.inr 0) (.inr 3) (.inr 1) (.inr 2),
    fun i => ([0,2,3,1] : List (Fin 4)).getD i.val (0),by decide +kernel,menu412⟩

def offer5 (n : ℕ) : Row .K5 :=
  (if n < 338 then 
    (if n < 299 then 
      (if n < 277 then 
        (if n < 264 then 
          (if n < 259 then 
            (if n < 257 then 
              (if n < 255 then 
                proposal254 else 
                proposal255) else 
              (if n < 258 then 
                proposal257 else 
                proposal258)) else 
            (if n < 262 then 
              (if n < 261 then 
                proposal259 else 
                proposal261) else 
              (if n < 263 then 
                proposal262 else 
                proposal263))) else 
          (if n < 271 then 
            (if n < 267 then 
              (if n < 265 then 
                proposal264 else 
                proposal265) else 
              (if n < 269 then 
                proposal267 else 
                proposal269)) else 
            (if n < 273 then 
              (if n < 272 then 
                proposal271 else 
                proposal272) else 
              (if n < 274 then 
                proposal273 else 
                (if n < 275 then 
                  proposal274 else 
                  proposal275))))) else 
        (if n < 287 then 
          (if n < 282 then 
            (if n < 280 then 
              (if n < 279 then 
                proposal277 else 
                proposal279) else 
              (if n < 281 then 
                proposal280 else 
                proposal281)) else 
            (if n < 285 then 
              (if n < 283 then 
                proposal282 else 
                proposal283) else 
              (if n < 286 then 
                proposal285 else 
                proposal286))) else 
          (if n < 293 then 
            (if n < 291 then 
              (if n < 289 then 
                proposal287 else 
                proposal289) else 
              (if n < 292 then 
                proposal291 else 
                proposal292)) else 
            (if n < 295 then 
              (if n < 294 then 
                proposal293 else 
                proposal294) else 
              (if n < 296 then 
                proposal295 else 
                (if n < 298 then 
                  proposal296 else 
                  proposal298)))))) else 
      (if n < 320 then 
        (if n < 308 then 
          (if n < 303 then 
            (if n < 301 then 
              (if n < 300 then 
                proposal299 else 
                proposal300) else 
              (if n < 302 then 
                proposal301 else 
                proposal302)) else 
            (if n < 305 then 
              (if n < 304 then 
                proposal303 else 
                proposal304) else 
              (if n < 306 then 
                proposal305 else 
                proposal306))) else 
          (if n < 313 then 
            (if n < 310 then 
              (if n < 309 then 
                proposal308 else 
                proposal309) else 
              (if n < 312 then 
                proposal310 else 
                proposal312)) else 
            (if n < 315 then 
              (if n < 314 then 
                proposal313 else 
                proposal314) else 
              (if n < 317 then 
                proposal315 else 
                (if n < 318 then 
                  proposal317 else 
                  proposal318))))) else 
        (if n < 329 then 
          (if n < 324 then 
            (if n < 322 then 
              (if n < 321 then 
                proposal320 else 
                proposal321) else 
              (if n < 323 then 
                proposal322 else 
                proposal323)) else 
            (if n < 327 then 
              (if n < 325 then 
                proposal324 else 
                proposal325) else 
              (if n < 328 then 
                proposal327 else 
                proposal328))) else 
          (if n < 333 then 
            (if n < 331 then 
              (if n < 330 then 
                proposal329 else 
                proposal330) else 
              (if n < 332 then 
                proposal331 else 
                proposal332)) else 
            (if n < 335 then 
              (if n < 334 then 
                proposal333 else 
                proposal334) else 
              (if n < 336 then 
                proposal335 else 
                (if n < 337 then 
                  proposal336 else 
                  proposal337))))))) else 
    (if n < 377 then 
      (if n < 358 then 
        (if n < 348 then 
          (if n < 343 then 
            (if n < 340 then 
              (if n < 339 then 
                proposal338 else 
                proposal339) else 
              (if n < 341 then 
                proposal340 else 
                proposal341)) else 
            (if n < 346 then 
              (if n < 345 then 
                proposal343 else 
                proposal345) else 
              (if n < 347 then 
                proposal346 else 
                proposal347))) else 
          (if n < 353 then 
            (if n < 351 then 
              (if n < 349 then 
                proposal348 else 
                proposal349) else 
              (if n < 352 then 
                proposal351 else 
                proposal352)) else 
            (if n < 355 then 
              (if n < 354 then 
                proposal353 else 
                proposal354) else 
              (if n < 356 then 
                proposal355 else 
                (if n < 357 then 
                  proposal356 else 
                  proposal357))))) else 
        (if n < 366 then 
          (if n < 362 then 
            (if n < 360 then 
              (if n < 359 then 
                proposal358 else 
                proposal359) else 
              (if n < 361 then 
                proposal360 else 
                proposal361)) else 
            (if n < 364 then 
              (if n < 363 then 
                proposal362 else 
                proposal363) else 
              (if n < 365 then 
                proposal364 else 
                proposal365))) else 
          (if n < 371 then 
            (if n < 368 then 
              (if n < 367 then 
                proposal366 else 
                proposal367) else 
              (if n < 369 then 
                proposal368 else 
                proposal369)) else 
            (if n < 373 then 
              (if n < 372 then 
                proposal371 else 
                proposal372) else 
              (if n < 374 then 
                proposal373 else 
                (if n < 376 then 
                  proposal374 else 
                  proposal376)))))) else 
      (if n < 395 then 
        (if n < 385 then 
          (if n < 381 then 
            (if n < 379 then 
              (if n < 378 then 
                proposal377 else 
                proposal378) else 
              (if n < 380 then 
                proposal379 else 
                proposal380)) else 
            (if n < 383 then 
              (if n < 382 then 
                proposal381 else 
                proposal382) else 
              (if n < 384 then 
                proposal383 else 
                proposal384))) else 
          (if n < 390 then 
            (if n < 388 then 
              (if n < 387 then 
                proposal385 else 
                proposal387) else 
              (if n < 389 then 
                proposal388 else 
                proposal389)) else 
            (if n < 392 then 
              (if n < 391 then 
                proposal390 else 
                proposal391) else 
              (if n < 393 then 
                proposal392 else 
                (if n < 394 then 
                  proposal393 else 
                  proposal394))))) else 
        (if n < 404 then 
          (if n < 399 then 
            (if n < 397 then 
              (if n < 396 then 
                proposal395 else 
                proposal396) else 
              (if n < 398 then 
                proposal397 else 
                proposal398)) else 
            (if n < 402 then 
              (if n < 401 then 
                proposal399 else 
                proposal401) else 
              (if n < 403 then 
                proposal402 else 
                proposal403))) else 
          (if n < 408 then 
            (if n < 406 then 
              (if n < 405 then 
                proposal404 else 
                proposal405) else 
              (if n < 407 then 
                proposal406 else 
                proposal407)) else 
            (if n < 410 then 
              (if n < 409 then 
                proposal408 else 
                proposal409) else 
              (if n < 411 then 
                proposal410 else 
                (if n < 412 then 
                  proposal411 else 
                  proposal412))))))))

private def permOfMaps {n : ℕ} (f g : Fin n → Fin n)
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : Equiv.Perm (Fin n) :=
  ⟨f,g,hl,hr⟩

private def p5x0 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,2,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,2,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x1 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,2,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,2,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x2 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,3,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,3,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x3 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,3,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,4,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x4 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,4,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,3,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x5 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,1,4,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,1,4,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x6 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,1,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,1,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x7 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,1,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,1,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x8 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,3,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,1,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x9 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,3,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,1,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x10 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,4,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,1,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x11 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,2,4,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,1,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x12 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,1,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,3,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x13 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,1,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,4,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x14 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,2,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,2,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x15 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,2,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,2,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x16 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,4,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,4,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x17 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,3,4,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,3,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x18 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,1,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,3,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x19 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,1,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,2,4,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x20 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,2,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,2,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x21 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,2,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,2,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x22 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,3,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([0,3,4,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x23 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([0,4,3,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([0,4,3,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x24 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,2,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,2,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x25 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,2,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,2,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x26 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,3,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,3,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x27 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,3,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,4,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x28 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,4,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,3,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x29 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,0,4,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,0,4,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x30 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,0,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,1,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x31 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,0,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,1,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x32 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,3,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,1,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x33 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,3,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,1,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x34 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,4,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,1,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x35 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,2,4,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,1,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x36 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,0,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,3,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x37 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,0,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,4,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x38 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,2,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,2,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x39 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,2,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,2,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x40 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,4,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,4,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x41 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,3,4,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,3,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x42 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,0,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,3,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x43 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,0,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,0,4,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x44 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,2,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,2,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x45 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,2,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,2,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x46 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,3,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,0,4,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x47 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([1,4,3,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,0,3,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x48 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,1,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,0,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x49 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,1,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,0,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x50 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,3,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,0,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x51 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,3,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,0,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x52 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,4,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,0,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x53 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,0,4,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,0,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x54 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,0,3,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,0,3,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x55 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,0,4,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,0,4,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x56 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,3,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,0,2,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x57 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,3,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,0,2,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x58 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,4,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,0,4,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x59 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,1,4,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,0,3,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x60 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,0,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,0,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x61 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,0,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,0,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x62 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,1,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,0,1,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x63 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,1,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,0,1,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x64 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,4,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,0,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x65 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,3,4,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,0,1,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x66 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,0,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,0,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x67 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,0,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,0,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x68 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,1,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,0,4,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x69 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,1,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,0,3,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x70 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,3,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,0,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x71 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([2,4,3,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,0,2,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x72 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,1,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,3,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x73 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,1,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,4,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x74 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,2,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,2,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x75 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,2,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,2,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x76 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,4,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,4,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x77 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,0,4,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,3,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x78 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,0,2,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,3,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x79 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,0,4,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,4,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x80 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,2,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,2,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x81 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,2,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,2,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x82 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,4,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,4,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x83 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,1,4,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,3,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x84 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,0,1,4] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,1,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x85 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,0,4,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,1,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x86 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,1,0,4] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,1,0,4] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x87 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,1,4,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,1,0,3] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x88 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,4,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,1,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x89 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,2,4,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,1,0,2] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x90 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,0,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,4,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x91 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,0,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,3,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x92 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,1,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,4,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x93 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,1,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,3,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x94 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,2,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,2,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x95 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([3,4,2,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,2,0,1] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x96 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,1,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,3,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x97 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,1,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,2,4,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x98 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,2,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,2,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x99 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,2,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,2,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x100 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,3,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([1,3,4,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x101 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,0,3,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([1,4,3,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x102 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,0,2,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,3,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x103 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,0,3,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,1,4,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x104 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,2,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,2,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x105 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,2,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,2,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x106 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,3,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,1,4,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x107 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,1,3,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,1,3,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x108 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,0,1,3] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,1,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x109 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,0,3,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,1,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x110 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,1,0,3] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,1,4,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x111 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,1,3,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,1,3,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x112 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,3,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,1,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x113 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,2,3,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,1,2,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x114 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,0,1,2] : List (Fin 5)).getD i.val (0)) (fun i => ([2,3,4,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x115 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,0,2,1] : List (Fin 5)).getD i.val (0)) (fun i => ([2,4,3,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x116 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,1,0,2] : List (Fin 5)).getD i.val (0)) (fun i => ([3,2,4,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x117 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,1,2,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,2,3,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x118 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,2,0,1] : List (Fin 5)).getD i.val (0)) (fun i => ([3,4,2,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

private def p5x119 : Equiv.Perm (Fin 5) :=
  permOfMaps (fun i => ([4,3,2,1,0] : List (Fin 5)).getD i.val (0)) (fun i => ([4,3,2,1,0] : List (Fin 5)).getD i.val (0)) (by decide +kernel) (by decide +kernel)

def relabel5 (n : ℕ) : Aut .K5 :=
  (if n < 60 then 
    (if n < 30 then 
      (if n < 15 then 
        (if n < 7 then 
          (if n < 3 then 
            (if n < 1 then 
              Aut.five p5x0 else 
              (if n < 2 then 
                Aut.five p5x1 else 
                Aut.five p5x2)) else 
            (if n < 5 then 
              (if n < 4 then 
                Aut.five p5x3 else 
                Aut.five p5x4) else 
              (if n < 6 then 
                Aut.five p5x5 else 
                Aut.five p5x6))) else 
          (if n < 11 then 
            (if n < 9 then 
              (if n < 8 then 
                Aut.five p5x7 else 
                Aut.five p5x8) else 
              (if n < 10 then 
                Aut.five p5x9 else 
                Aut.five p5x10)) else 
            (if n < 13 then 
              (if n < 12 then 
                Aut.five p5x11 else 
                Aut.five p5x12) else 
              (if n < 14 then 
                Aut.five p5x13 else 
                Aut.five p5x14)))) else 
        (if n < 22 then 
          (if n < 18 then 
            (if n < 16 then 
              Aut.five p5x15 else 
              (if n < 17 then 
                Aut.five p5x16 else 
                Aut.five p5x17)) else 
            (if n < 20 then 
              (if n < 19 then 
                Aut.five p5x18 else 
                Aut.five p5x19) else 
              (if n < 21 then 
                Aut.five p5x20 else 
                Aut.five p5x21))) else 
          (if n < 26 then 
            (if n < 24 then 
              (if n < 23 then 
                Aut.five p5x22 else 
                Aut.five p5x23) else 
              (if n < 25 then 
                Aut.five p5x24 else 
                Aut.five p5x25)) else 
            (if n < 28 then 
              (if n < 27 then 
                Aut.five p5x26 else 
                Aut.five p5x27) else 
              (if n < 29 then 
                Aut.five p5x28 else 
                Aut.five p5x29))))) else 
      (if n < 45 then 
        (if n < 37 then 
          (if n < 33 then 
            (if n < 31 then 
              Aut.five p5x30 else 
              (if n < 32 then 
                Aut.five p5x31 else 
                Aut.five p5x32)) else 
            (if n < 35 then 
              (if n < 34 then 
                Aut.five p5x33 else 
                Aut.five p5x34) else 
              (if n < 36 then 
                Aut.five p5x35 else 
                Aut.five p5x36))) else 
          (if n < 41 then 
            (if n < 39 then 
              (if n < 38 then 
                Aut.five p5x37 else 
                Aut.five p5x38) else 
              (if n < 40 then 
                Aut.five p5x39 else 
                Aut.five p5x40)) else 
            (if n < 43 then 
              (if n < 42 then 
                Aut.five p5x41 else 
                Aut.five p5x42) else 
              (if n < 44 then 
                Aut.five p5x43 else 
                Aut.five p5x44)))) else 
        (if n < 52 then 
          (if n < 48 then 
            (if n < 46 then 
              Aut.five p5x45 else 
              (if n < 47 then 
                Aut.five p5x46 else 
                Aut.five p5x47)) else 
            (if n < 50 then 
              (if n < 49 then 
                Aut.five p5x48 else 
                Aut.five p5x49) else 
              (if n < 51 then 
                Aut.five p5x50 else 
                Aut.five p5x51))) else 
          (if n < 56 then 
            (if n < 54 then 
              (if n < 53 then 
                Aut.five p5x52 else 
                Aut.five p5x53) else 
              (if n < 55 then 
                Aut.five p5x54 else 
                Aut.five p5x55)) else 
            (if n < 58 then 
              (if n < 57 then 
                Aut.five p5x56 else 
                Aut.five p5x57) else 
              (if n < 59 then 
                Aut.five p5x58 else 
                Aut.five p5x59)))))) else 
    (if n < 90 then 
      (if n < 75 then 
        (if n < 67 then 
          (if n < 63 then 
            (if n < 61 then 
              Aut.five p5x60 else 
              (if n < 62 then 
                Aut.five p5x61 else 
                Aut.five p5x62)) else 
            (if n < 65 then 
              (if n < 64 then 
                Aut.five p5x63 else 
                Aut.five p5x64) else 
              (if n < 66 then 
                Aut.five p5x65 else 
                Aut.five p5x66))) else 
          (if n < 71 then 
            (if n < 69 then 
              (if n < 68 then 
                Aut.five p5x67 else 
                Aut.five p5x68) else 
              (if n < 70 then 
                Aut.five p5x69 else 
                Aut.five p5x70)) else 
            (if n < 73 then 
              (if n < 72 then 
                Aut.five p5x71 else 
                Aut.five p5x72) else 
              (if n < 74 then 
                Aut.five p5x73 else 
                Aut.five p5x74)))) else 
        (if n < 82 then 
          (if n < 78 then 
            (if n < 76 then 
              Aut.five p5x75 else 
              (if n < 77 then 
                Aut.five p5x76 else 
                Aut.five p5x77)) else 
            (if n < 80 then 
              (if n < 79 then 
                Aut.five p5x78 else 
                Aut.five p5x79) else 
              (if n < 81 then 
                Aut.five p5x80 else 
                Aut.five p5x81))) else 
          (if n < 86 then 
            (if n < 84 then 
              (if n < 83 then 
                Aut.five p5x82 else 
                Aut.five p5x83) else 
              (if n < 85 then 
                Aut.five p5x84 else 
                Aut.five p5x85)) else 
            (if n < 88 then 
              (if n < 87 then 
                Aut.five p5x86 else 
                Aut.five p5x87) else 
              (if n < 89 then 
                Aut.five p5x88 else 
                Aut.five p5x89))))) else 
      (if n < 105 then 
        (if n < 97 then 
          (if n < 93 then 
            (if n < 91 then 
              Aut.five p5x90 else 
              (if n < 92 then 
                Aut.five p5x91 else 
                Aut.five p5x92)) else 
            (if n < 95 then 
              (if n < 94 then 
                Aut.five p5x93 else 
                Aut.five p5x94) else 
              (if n < 96 then 
                Aut.five p5x95 else 
                Aut.five p5x96))) else 
          (if n < 101 then 
            (if n < 99 then 
              (if n < 98 then 
                Aut.five p5x97 else 
                Aut.five p5x98) else 
              (if n < 100 then 
                Aut.five p5x99 else 
                Aut.five p5x100)) else 
            (if n < 103 then 
              (if n < 102 then 
                Aut.five p5x101 else 
                Aut.five p5x102) else 
              (if n < 104 then 
                Aut.five p5x103 else 
                Aut.five p5x104)))) else 
        (if n < 112 then 
          (if n < 108 then 
            (if n < 106 then 
              Aut.five p5x105 else 
              (if n < 107 then 
                Aut.five p5x106 else 
                Aut.five p5x107)) else 
            (if n < 110 then 
              (if n < 109 then 
                Aut.five p5x108 else 
                Aut.five p5x109) else 
              (if n < 111 then 
                Aut.five p5x110 else 
                Aut.five p5x111))) else 
          (if n < 116 then 
            (if n < 114 then 
              (if n < 113 then 
                Aut.five p5x112 else 
                Aut.five p5x113) else 
              (if n < 115 then 
                Aut.five p5x114 else 
                Aut.five p5x115)) else 
            (if n < 118 then 
              (if n < 117 then 
                Aut.five p5x116 else 
                Aut.five p5x117) else 
              (if n < 119 then 
                Aut.five p5x118 else 
                Aut.five p5x119)))))))

end
end Kuratowski.OnePart.Pass
