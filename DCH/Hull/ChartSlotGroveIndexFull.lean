module

public import DCH.Hull.ChartSlotGroveIndexResolve
import Mathlib.Tactic

/-! Both Replace calls and the vertical publication work. Attaching fresh inputs and following anchors costs 11 per new source and 21 per reported cell. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}

variable {first : Word}

def program : Routine 16 9 := .seq 0 (.seq 0 resolve patch) ReturnLinks.code

def RepairedCaches (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9)
    (skip : List Point) (P Q : List Vertex) :=
  ∃t u X Y loc name A B E F K,Resolved v w s u skip ∧ Anchored v w s u skip P Q ∧
    Patched v w s u t X Y loc name A B E F K ∧ Scanned t.heap c.heap (X++Y) ∧
    ReturnLinks.Paired c.heap X Y v.child v.root ∧ Below c.heap P Q X

open ReturnLinks in
theorem program_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skipped c,program.Runs (s.put 15 first) c
      (stepCost v skipped+11*(input_).length+36*(report_).length+43)
      (s.size+volume v) ∧ Complete v w s c skipped P Q ∧
      RepairedCaches v w s c skipped P Q := by
  obtain ⟨skip,u,first,res,arg,index⟩ := resolve_runs pending passed pkt feed
  obtain ⟨X,Y,loc,name,A,B,E,F,edits⟩ := res.edits
  obtain ⟨t,K,last,done_⟩ := patch_runs res edits
  have prior : Step v w s t skip :=
    ⟨res.path,done_.window,done_.parent,fun _ hi off => done_.frame res hi off,
      u,X,Y,loc,name,A,B,E,F,K,res,done_⟩
  obtain ⟨c,links,fixed,fr,paired,outside⟩ := code_runs_keep res done_
  have len : X.length=(report_).length := by
    simpa using congrArg List.length done_.input.returned.low.order
  have amount : c.size=t.size := congrArg Finset.card fr.1
  have go := Routine.seq_runs 0 first last
  refine ⟨skip,c,(Routine.seq_runs 0 go links).mono ?_ ?_,
    ⟨⟨prior.receipt,keep_window prior.window fixed fr (untouched_root done_),
      (fixed _ (by decide)).trans prior.parent,amount.trans prior.size,
      fun _ live off => paired_frame res done_ fr live off,
      t,u,X,Y,loc,name,A,B,E,F,K,prior,res,done_,fixed,fr,paired⟩,
    t,u,X,Y,loc,name,A,B,E,F,K,res,done_,fr,paired,attached done_ arg outside⟩,
    t,u,X,Y,loc,name,A,B,E,F,K,res,index,done_,fr,paired,attached done_ arg outside⟩
  · unfold stepCost;omega
  exact max_le (max_le le_rfl first.output_size)
    (le_trans last.output_size first.output_size)


open RecordFields
open Compact

theorem indexed_growing : Growing indexedCall := by
  have copy : Growing clone := Lift.checkedBlocks ForkPath.Borrowed.blocks (by decide)
  have indexed (d : Bool) : Growing (ArenaEdit.edit d) := by
    intro pc
    have ok := Guard.edit_checked d pc
    cases h : (ArenaEdit.edit d).code pc <;> simp_all only [Guard.Stable,Allowed]
  have side (d : Bool) : Growing (Zig.Trim.indexedAlgorithm d) :=
    ((copy.seq Write.growing 0).seq (indexed d) 0).seq ((growing_rebuild d).seq growing_deliver _) _
  have arena : Growing Zig.Trim.indexedArena :=
    (script_effect true _ _).seq ((side true).branch (side false) _) _
  exact (wake_effect.seq (script_effect true _ _) _).seq (arena.bank 6) _

theorem program_growing : Growing program := by
  have sub : Growing call := wake_effect.seq (growing_arena.bank 6) 0
  have run : Growing resolve :=
    indexed_growing.seq (growing.seq ((script_effect true _ _).seq sub _) _) _
  exact (run.seq patch_effect 0).seq ReturnLinks.growing 0

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
