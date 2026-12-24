module

public import DCH.Hull.ChartSlotPeelAnchorNames
import Mathlib.Tactic

/-! Run the lower indexed replacement using the exposed occurrence and child packet. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)

open JoinDelete.Physical.ReplyCopy (Passed)
open JoinDelete.Physical.ForkPath (Packet)
variable {first : Word}
theorem managed_lower (ledger : Managed v.pair e)
    (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃e' skipped t loc ticks high,
      JoinCall e s v.side p input_ first v.before e' t ticks high ∧
      e'.valid v.after loc ∧
      ticks+e'.phi≤e.phi+(lowerRate+5)*(1+(input_).length+(report_).length) ∧
      high≤s.size+lowerSpace*(1+Compact.Zig.RimDelete.count v.before+(input_).length) ∧
      Lower v s t skipped loc ∧ Backing v t loc P Q := by
  have entry := lower_fields pending _ v.middle
  rw [v.py] at entry
  obtain ⟨legal,eq,away,dis,replies⟩ := v.lower
  rw [←eq] at dis replies
  have addr := pending.forward.header.trans (congrArg some passed.level.symm)
  obtain ⟨e',skip,t,loc,time_,peak,run,next,cost,cap,done_,stored⟩ :=
    Charged.call (I:=v.before) ledger s pending.lower_ready rfl (lowStored active pending)
      passed.occurrence entry pkt (fun _ hit => (v.fresh hit).2.2.2)
      legal away dis feed addr v.lower_private
  rw [replies] at cost
  rw [eq] at stored next
  exact ⟨e',skip,t,loc,time_,peak,run,next,cost,cap,done_,stored⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
