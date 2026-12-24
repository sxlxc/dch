module

public import DCH.Hull.ChartSlotCompanionMint
import Mathlib.Tactic

/-! Minting uses two physical rows and keeps the caller's locators and packet head unchanged. -/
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

theorem minted_runs (ready : Start s_ arena frame heap mate)
    (payload : readable d heap p) (ptr : s_.reg 2=.ptr (d.base p))
    (parent : s_.reg 12=.ptr root) :
    ∃t back J next i,(Lift.program mint).Runs s_ t 42 (s_.size+2) ∧
      Start t back frame J next ∧ Extends heap J ∧ Lift.Kept heap arena mate J back next ∧
      t.reg 0=s_.reg 0 ∧ t.reg 2=.ptr i ∧ t.reg 12=.ptr root ∧ Detached d J p i := by
  let before := Lift.window s_ heap
  let after := minted before (d.base p)
  have call : mint.Runs before after 6 (before.size+1) := mint_runs ptr
  obtain ⟨t,back,g,J,next,run,res⟩ := Lift.translated mint_growing call ready.ready ready.data
  have good := Lift.opened_out call ready.ready mint_growing
  have opened_ := Lift.renamed_opened (a:=after) good res.image
  have eq : t.reg ∘ reg=HeapFrame.row g after.reg := funext res.heap.ports
  have more : Extends heap J :=
    Lift.retained res.image (mint_extends before _) ready.ready.1 res.held

  have save (i : Fin 26) (unmodified : after.reg i=before.reg i) :
      t.reg (reg i)=before.reg i := by
    rw [res.heap.ports,row_apply,unmodified]
    have held := ready.ready.2 i
    change Lift.Live heap (before.reg i) at held
    cases hit : before.reg i with
    | nil => rfl
    | scalar _ => rfl
    | ptr j => rw [HeapFrame.word,res.held j (held j hit)]
  refine ⟨t,back,J,next,g (Reserve.high heap),run.mono le_rfl (by omega),
    ⟨by rw [eq];exact opened_,by rw [eq];exact res.heap⟩,more,res.retains,
    save 0 rfl,?_,(save 12 rfl).trans parent,?_⟩
  · exact res.heap.ports 2
  exact mint_raw (u:=before) payload res.held more res.image

theorem Detached.more {i : ℕ} (old : Detached d H p i) (sub : Extends H J) :
    Detached d J p i := by
  obtain ⟨r,rd,x,y⟩ := old.payload.2
  exact ⟨⟨Merger.Physical.SourceSplice.Extends.read sub old.payload.1,r,sub _ _ rd,x,y⟩,
    Merger.Physical.SourceSplice.Extends.read sub old.bottom⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
