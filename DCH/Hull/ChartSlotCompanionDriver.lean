module

public import DCH.Hull.ChartSlotCompanionMinted
import Mathlib.Tactic

/-! Select the three inputs on the 37-register descent path, retaining the chart's untouched ports. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

abbrev Driver := Store 40 6
abbrev Stage := Routine 40 6

def selectors : Fin 28 → Fin 40 :=
  ![2,3,37,6,7,9,11,15,16,17,18,19,4,20,21,22,23,24,26,27,28,29,30,31,32,38,39,25]

def layout : Fin 28 ↪ Fin 40 :=
  ⟨selectors,by
    have inj : ∀i j,selectors i=selectors j → i=j := by decide
    exact fun i j => inj i j⟩

def fetch (s : Driver) : Lift.Companion.Packed 16 := RegisterMap.gather layout s
def sendBack (s : Driver) (t : Lift.Companion.Packed 16) : Driver :=
  RegisterMap.store layout s.reg t
def local37 (s : Driver) : Descent.Machine := Store.base (K:=3) s

theorem through {P : Routine 28 6} {s : Driver} {n peak : ℕ}
    (run : P.Runs (fetch s) t n peak) :
    (RegisterMap.program P layout).Runs s (sendBack s t) n peak := by
  have h := RegisterMap.runs _ layout s.reg run
  rwa [fetch,RegisterMap.store_gather] at h

theorem backed (s : Driver) (t : Lift.Companion.Packed 16) :
    Grove.Hands (local37 s) (local37 (sendBack s t)) := by
  have ne : ∀i : Fin 37,i∈[5,10,12,13,14,33,34,35,36] → ∀j,layout j≠Fin.castAdd 3 i := by decide
  exact fun i hi => RegisterMap.outside _ _ _ (ne i hi)

theorem restored (s : Driver) (ready : Start t back frame J next) :
    Descent.Ready (local37 (sendBack s t)) J next back frame := by
  refine ⟨ready.data.union,ready.data.disjoint,ready.data.heap,?_⟩
  change Release back (RegisterMap.words layout s.reg t.reg (layout 27))
  rw [RegisterMap.inside]
  exact ready.data.release

def clean : List (Fin 26) :=
  [1,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25]

def init : Routine 28 6 := (Lift.clears clean).code 0

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
