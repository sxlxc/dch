module

public import DCH.Hull.ChartSlotCompanionNames
import Mathlib.Tactic

/-! Execute the next requested deletion on the same six-field chart and return the threshold predicate in the physical registers. -/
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

def choose (e : Lift.Companion.Packed 16) (d : JoinDelete.Physical.Directory) (p : Point) :=
  e.put (reg (pin (0 : Fin 16))) (.ptr (d.base p))

theorem compare_packed {m : ExtractorMove.Mem}
    (ports : ∀i : Fin 16,e.reg (reg (pin i))=HeapFrame.word g (m.reg i)) :
    (Comparison.less (reg (pin (5 : Fin 16))) (reg (pin (7 : Fin 16)))).target e=
      (Comparison.less 5 7).target m := by
  cases l : m.reg 5 <;> cases r : m.reg 7 <;> simp [Comparison.target,ports,l,r,HeapFrame.word]

structure Observed (V : Visit d live step root leaf child X n b p take E)
    (heap : Rows 9) (t : Lift.Companion.Packed 16) (M : Rows 9) : Prop where
  copy : ∃(g : Names) (L : Rows 9), Extends L M ∧ Embeds g ∅ V.dest.heap L ∧
    (∀i∈heap.keys,g i=i) ∧ (∀i : Fin 16,t.reg (reg (pin i))=HeapFrame.word g
      ((loaded V.dest child leaf V.sib.store (V.xs.toFinset.erase p)).reg i))
  parent : t.reg (reg (pin (12 : Fin 16)))=.ptr root
  locator : t.reg (reg (pin (2 : Fin 16)))=.ptr V.v.addr
  output : take=true → Packet d M (report_ b p) (t.reg (reg (pin (0 : Fin 16))))
  density : (Comparison.less (reg (pin (5 : Fin 16))) (reg (pin (7 : Fin 16)))).target t =
    some (decide (needsExtraction V.sib.store (V.xs.toFinset.erase p)))

theorem Reopened.inspect_runs
    (called : q.Reopened rep pivot send ps step a cache table f n b e back frame J next used s_ heap)
    (sub : Extends K heap)
    (V : Visit d live step root leaf child q.fork.upper n b p take E) :
    ∃t k M next' spent,
      (finish (inspect take E)).Runs (choose e d p) t
        (7*(27*spent+16*(used+spent)+8)) (e.size+2*spent) ∧
      Start t k frame M next' ∧ Lift.Kept J back next M k next' ∧
      used+spent≤44*(charge a b+(V.ticks+21))+9 ∧ Observed V heap t M := by
  obtain ⟨opened⟩ := called.packed
  have hit : p∈UpperChain b.store := by
    rw [←called.native.origin.displayed,←V.point]
    exact List.mem_map_of_mem V.addr
  have ready := opened.put 0 (called.handle hit)
  obtain ⟨t,k,M,next',g,L,spent,run,state,kept,fee,rest,image,fixed,ports⟩ :=
    finish_runs ready V.inspect_runs
  have rootEq := fixed _ (Finmap.mem_of_lookup_eq_some (sub _ _ q.parent.data))
  have fresh := fixed _ (JoinFork.extends_mem sub (q.parent.level.cells.live _ (List.mem_map_of_mem V.addr)))
  refine ⟨t,k,M,next',spent,run,state,kept,fee,⟨g,L,rest,image,fixed,ports⟩,?_,?_,?_,?_⟩
  · have eq : t.reg (reg (pin (12 : Fin 16)))=HeapFrame.word g (V.dest.reg 12) := ports 12
    rw [eq,V.parent,HeapFrame.word,rootEq]
  · have eq : t.reg (reg (pin (2 : Fin 16)))=HeapFrame.word g (V.dest.reg 2) := ports 2
    rw [eq,V.slot,HeapFrame.word,fresh]
  · intro yes
    have eq : t.reg (reg (pin (0 : Fin 16)))=HeapFrame.word g (V.dest.reg 0) := ports 0
    rw [eq]
    exact called.announced sub fixed (Lift.Companion.packet image rest (V.output yes))
  · rw [compare_packed ports]
    exact (operands_exec _ V.parent V.counts).2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
