module

public import DCH.Hull.ChartSlotPeelAnchorFirst
public import DCH.Hull.ChartSlotGroveTableKeys
import Mathlib.Tactic

/-! Every physical stage of an anchor invocation preserves allocated rows. -/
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

open Compact.Zig.Port.Anchor (startCost startPeak open_stored Opened)
open Compact.Zig.RimDelete (count count_delta visible_count)
open Merger.Physical.PaperReplace.Direct
open Merger.Physical.PaperReplace.Direct.Junction.Gaps.Books (ResidentState)
open JoinDelete.Physical.ExtractorMove (Local)

local notation "size_" => Compact.Zig.RimDelete.count

open PointerMachine.RecordFields
open Upward (growing_keys)
open Compact in
theorem indexed_arena (side : Bool) : Growing (ArenaEdit.indexed side) := by
  have copy : Growing clone := Lift.checkedBlocks ForkPath.Borrowed.blocks (by decide)
  have indexed (d : Bool) : Growing (ArenaEdit.edit d) := by
    intro pc
    have ok := Guard.edit_checked d pc
    cases h : (ArenaEdit.edit d).code pc <;> simp_all only [Guard.Stable,Allowed]
  exact (copy.seq Write.growing 0).seq (indexed side) 0

open Compact in
private theorem feed_keys {u v : Local} {ids : List ℕ} {cost : ℕ}
    (run : Zig.Port.Feed u ids v cost) : u.heap.keys ⊆ v.heap.keys := by
  have grow : Growing Mark.write := growing_narrow _ (script_effect true _ _)
  induction run with
  | end_ write => exact fun _ hi => growing_keys write grow hi
  | cons write _ ih => exact fun _ hi => ih (growing_keys write grow hi)

theorem join_keys {L : List Point} {side : Bool}
    (run : JoinCall e s side p L first I e' t ticks high) :
    s.heap.keys ⊆ t.heap.keys := by
  obtain ⟨u,pre,ans,links,m,⟨D,dir,l,r,A,B,es,W,Z,loc,inv⟩,rfl,_⟩ := run
  obtain ⟨v,entry,_,pass⟩ := inv.trace.action
  obtain ⟨w,n,ids,edits,_,_,feed,post⟩ := pass.stores
  intro i hi
  exact growing_keys post growing_deliver (feed_keys feed (growing_keys edits (indexed_arena _)
    (growing_keys entry (script_effect true _ _) (growing_keys pre (script_effect true _ _) hi))))

theorem Climb.keys (run : Climb v e s e' c ticks high) : s.heap.keys ⊆ c.heap.keys := by
  obtain ⟨t,_,pre,⟨u,a,_,⟨_,_,_,_,_,low,travel,route,high_,_⟩,put,scan,_⟩,_⟩ := run
  intro i hi
  exact growing_keys scan ReturnLinks.growing (growing_keys put patch_effect
    (growing_keys high_ (growing_arena.bank 6) (growing_keys route (script_effect true _ _)
      (growing_keys travel growing (join_keys low (growing_keys pre relay_growing hi))))))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
