module

public import DCH.Hull.ChartSlotPeelShelterRemount
import Mathlib.Tactic

/-! Run the resident upward step with both replacement calls, packet transfer, and private cache ownership. -/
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


local notation "input_" => (packet v.chosen.lines p)
def fastClimb (shortcut : Bool) : Routine 16 9 := .seq 0 relay (fastProgram shortcut)
def fastCharge (v : Layer hs ranks d p H) (skip : List Point) :=
  2536+376*(packet v.chosen.lines p).length+1183*(packet v.lines p).length+320*skip.length

theorem fastClimb_runs {shortcut : Bool} (safe : shortcut=true → report_=[]) (linked : Online v.pair) (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (win : Window d p v.chosen.lines v.nodeOf s)
    (active : Preserved s.heap v.nodeOf (pair v.leftCells v.rightCells v.side) p) (old : Old v) :
    ∃skip c,(fastClimb shortcut).Runs s c (fastCharge v (Compact.Zig.Trim.chargedList shortcut skip)) c.size ∧ Went v w s c skip := by
  obtain ⟨Y,t,thread,go,fresh,pkt,more,arg,parent,feed⟩ := relay_args pending curr win active old
  obtain ⟨skip,c,run,done_,after_⟩ := fastProgram_runs safe linked parent arg pkt feed
  have sz : t.size=s.size+(input_).length := by
    obtain ⟨cells,alloc,_,_,points,_⟩ := fresh
    have len : cells.length=(input_).length := by rw [←points,List.length_map]
    simpa only [Store.size,List.length_map,len] using alloc.size
  have room := done_.repaired.size
  refine ⟨skip,c,(Routine.seq_runs 0 go run).mono (by unfold fastCost fastCharge;omega) (by omega),
    done_.repaired.receipt,done_.repaired.window,done_.repaired.parent,
    retained done_,?_,⟨Y,t,thread,fresh,more,after_⟩,Y,t,thread,fresh,more,done_⟩
  unfold volume at room
  omega


theorem fast_scratch {shortcut : Bool} (safe : shortcut=true → report_=[]) (linked : Online v.pair) (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) (old : Old v)
    (run : (fastClimb shortcut).Runs s c (fastCharge v (Compact.Zig.Trim.chargedList shortcut skipped)) c.size) :
    Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
    Wire.word c.heap v.root 7=Wire.word H v.root 7 := by
  obtain ⟨Z,a,_,init,_,pkt,_,arg,parent,feed⟩ :=
    relay_args pending curr win
      (active _ v.selected_tree.current.thread) old
  obtain ⟨_,b,first,res,_,_⟩ := fastResolve_runs safe linked parent arg pkt feed
  obtain ⟨_,_,_,_,_,_,_,_,edits⟩ := res.edits
  obtain ⟨m,_,last,put⟩ := patch_runs res edits
  obtain ⟨e,links,_,scan,_⟩ := ReturnLinks.code_runs_keep res put
  have issued := Routine.seq_runs 0 init (Routine.seq_runs 0 (Routine.seq_runs 0 first last) links)
  rw [SlotSplice.Scratch.same run issued]
  obtain ⟨bot,top⟩ := patch_scratch res edits last
  have pass (i) (hi : i∈publicNodes v) :
      Wire.word b.heap i 7=Wire.word H i 7 :=
    (active_rows res _ hi 7).trans (res.old.records _ (categories v hi).1 7 (.inl (by decide)))
  exact ⟨(scan.2.2 _ 7 (by decide) (by decide)).trans
      (bot.trans (pass _ (List.mem_append_left _ List.mem_cons_self))),
    (scan.2.2 _ 7 (by decide) (by decide)).trans
      (top.trans (pass _ (List.mem_append_right _ List.mem_cons_self)))⟩


open RecordFields
open Compact

theorem warm_growing (shortcut : Bool) : Growing (warmCall shortcut) := by
  have copy : Growing clone := Lift.checkedBlocks ForkPath.Borrowed.blocks (by decide)
  have indexed (d : Bool) : Growing (ArenaEdit.edit d) := by
    intro pc
    have ok := Guard.edit_checked d pc
    cases h : (ArenaEdit.edit d).code pc <;> simp_all only [Guard.Stable,Allowed]
  have side (d : Bool) : Growing (Zig.Trim.indexedAlgorithm d) :=
    ((copy.seq Write.growing 0).seq (indexed d) 0).seq ((growing_rebuild d).seq growing_deliver _) _
  have arena : Growing Zig.Trim.indexedArena :=
    (script_effect true _ _).seq ((side true).branch (side false) _) _
  have quick (d : Bool) : Growing (Zig.Trim.guardedAlgorithm d) :=
    ((copy.seq Write.growing 0).seq (indexed d) 0).seq (((script_effect true _ _).seq
      ((script_effect true _ _).seq (growing_narrow _ (script_effect true _ _)) _) _).seq growing_deliver _) _
  have ok : Growing Zig.Trim.guardedArena :=
    (script_effect true _ _).seq ((quick true).branch (quick false) _) _
  have sel : Growing (Zig.Trim.selectedArena shortcut) := by
    cases shortcut
    · exact arena
    exact ok
  exact (script_effect true _ _).seq (sel.bank 6) _

theorem fastProgram_growing (shortcut : Bool) : Growing (fastProgram shortcut) := by
  have sub : Growing linkedCall := growing_arena.bank 6
  have run : Growing (fastResolve shortcut) :=
    (warm_growing shortcut).seq (growing.seq ((script_effect true _ _).seq sub _) _) _
  exact (run.seq patch_effect 0).seq ReturnLinks.growing 0


theorem fastClimb_growing (shortcut : Bool) : Growing (fastClimb shortcut) :=
  relay_growing.seq (fastProgram_growing shortcut) _


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
