module

public import DCH.Hull.ChartSlotCompanionTogether
public import DCH.Hull.ChartSlotGroveIndexOthers
public import DCH.Hull.ChartSlotArgs
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Reserve a physical return locator and link it to the original base, without allocating a second coordinate record. -/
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

def fill : Script 26 9 := ops [.write 1 0 2,.assignment (.copy 1 2)]
def mint : Routine 26 9 := .seq 0 (Lift.Companion.allocate (R:=20) 1) (fill.code 0)
def minted (u : Lift.Raw 26) (base : ℕ) : Lift.Raw 26 :=
  let j := Reserve.high u.heap
  ⟨Function.update (Function.update u.reg 1 (.ptr j)) 2 (.ptr j),
    u.heap.insert j (Function.update (fun _ => .nil) 0 (.ptr base))⟩

theorem mint_growing : Growing mint :=
  (growing_allocate (R:=20) 1).seq (script_effect true fill 0) 0

theorem mint_runs (ptr : u.reg 2=.ptr base) :
    mint.Runs u (minted u base) 6 (u.size+1) := by
  have ev : fill.exec (allocated (R:=20) u 1)=some (minted u base) := by
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,allocated,Store.put,minted,ptr,
      Finmap.insert_insert]
  have call := Lift.Companion.alloc_runs (R:=20) u 1
  exact (Routine.seq_runs 0 call (fill.sound 0 ev).1).mono le_rfl
    (max_le le_rfl call.output_size)

theorem mint_extends (u : Lift.Raw 26) (base : ℕ) :
    Extends u.heap (minted u base).heap := by
  intro i r rd
  have ne : i≠Reserve.high u.heap := (Reserve.lt
    (show i∈u.heap.keys from Finmap.mem_of_lookup_eq_some rd)).ne
  rw [minted,Finmap.lookup_insert_of_ne _ ne,rd]

theorem mint_raw (x : readable d u.heap p) (held : ∀i∈u.heap.keys,g i=i)
    (more : Extends u.heap J)
    (image : Embeds g ∅ (minted u (d.base p)).heap J) :
    Detached d J p (g (Reserve.high u.heap)) := by
  obtain ⟨r,rd,xy⟩ := Option.map_eq_some_iff.mp x.1
  have yy : r 1=.scalar p.2 := by simpa [FingerTree.Code.read,rd] using x.2
  have live : d.base p∈u.heap.keys := Finmap.mem_of_lookup_eq_some rd
  have fresh := image.localRow _ _ (show (minted u (d.base p)).heap.lookup (Reserve.high u.heap)=some (Function.update (fun _ => .nil) 0 (.ptr (d.base p))) from Finmap.lookup_insert _)
  refine ⟨⟨?_,r,more _ _ rd,xy,yy⟩,?_⟩
  · apply Option.map_eq_some_iff.mpr
    refine ⟨_,fresh,?_⟩
    rw [row_apply,Function.update_self,HeapFrame.word,held _ live]
  exact Option.map_eq_some_iff.mpr ⟨_,fresh,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
