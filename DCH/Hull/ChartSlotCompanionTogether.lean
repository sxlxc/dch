module

public import DCH.Hull.ChartSlotCompanionInspect
import Mathlib.Tactic

/-! Two physically distinct public invocations on the same packed heap. A point may be chosen after the rebuilt state has returned to its caller. -/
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

local notation "raw_" => native s_ heap

open Lift.Companion (launch launch_runs finish finish_runs Open)
open Paper.Refresh (Decision LowerTree checkedFirst throughReport)
variable {e t : Lift.Companion.Packed 16} {back : Rows 6} {n : ExtractorMove.Mem}
  {used : ℕ} {next : ℕ → ℕ}

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
open ForkPath
open Merger (LocatorTable CallResult)
variable {q}


local notation "visitCredit" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "visitRate" => (Uniform.rate meter+412+437+2114)

variable {take : Bool} {E : Routine 16 9}

local notation "slot_" => (fun i : Fin 16 => reg (pin i))

def bill (used spent : ℕ) := 7*(27*used+7)+7*(27*spent+16*(used+spent)+8)

theorem sum_paid {used spent work ticks before_ after rate n : ℕ}
    (cumulative : used+spent≤44*(work+(ticks+21))+9)
    (fee : ticks+21+after≤before_+rate*(1+n)) :
    bill used spent + 13244*after ≤ 13244*(work+before_+rate*(1+n))+2814 := by
  unfold bill
  omega

theorem together (q : Mounted H K d S T A B l r child leaf root)
    (start : Start s_ arena frame heap mate) (sub : Extends K heap)
    (entry : q.Entered rep raw_ pivot send ps a)
    (recurse : q.Recurse rep raw_ pivot send ps Q step live budget)
    (below : ∀k z,q.Framed rep raw_ pivot send ps k z → LowerTree d live root leaf k z.store)
    (cache : Paper.Cache) (table : LocatorTable) (f : Form) :
    ∃n b e k J next used,
      (launch (rebuild Q)).Runs s_ e (7*(27*used+7)) (s_.size+2*(1+used)) ∧
      Start e k frame J next ∧ Lift.Kept heap arena mate J k next ∧
      q.Reopened rep pivot send ps step a cache table f n b e k frame J next used s_ heap ∧
      ∀p∈UpperChain b.store,(∀x∈report_ b p,live x=true) →
      ∀(take : Bool) (E : Routine 16 9),
      ∃V : Visit d live step root leaf child q.fork.upper n b p take E,
      ∃t w M last_ spent,
        (finish (inspect take E)).Runs (choose e d p) t
          (7*(27*spent+16*(used+spent)+8)) (e.size+2*spent) ∧
        Start t w frame M last_ ∧ Lift.Kept heap arena mate M w last_ ∧ Observed V heap t M ∧
        used+spent≤44*(charge a b+(V.ticks+21))+9 ∧
        bill used spent + 13244*visitCredit V.ans.state ≤
          13244*(charge a b+visitCredit V.cm+visitRate*(1+(newlyVisible b.store (b.store.erase p)).length))+2814 := by
  obtain ⟨n,b,e,k,J,next,used,run,after,kept,_,opened⟩ :=
    q.open_rebuild start entry recurse cache table f
  refine ⟨n,b,e,k,J,next,used,run,after,kept,opened,?_⟩
  intro p hp living take E
  obtain ⟨V⟩ := opened.visit recurse below hp living take E
  obtain ⟨t,w,M,last_,spent,go,done_,pres,paid,out⟩ := opened.inspect_runs sub V
  exact ⟨V,t,w,M,last_,spent,go,done_,kept.trans pres,out,paid,sum_paid paid V.fee⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
