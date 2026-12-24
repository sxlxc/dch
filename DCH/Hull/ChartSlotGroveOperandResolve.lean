module

public import DCH.Hull.ChartSlotGroveOperandTrace
import Mathlib.Tactic

/-! Resolve the private calls with the actual child-occurrence pass in between, charging all traversals. -/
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

def resolveChildren : Routine 16 9 :=
  .seq 0 call (.seq 0 traverse (.seq 0 (routing.code 0) call))

def Attached (v : Layer hs ranks d p H) (u : Store 16 9) (A B : List Vertex) :=
  ∃X loc,Piece d u.heap (packet v.lines p) (u.reg 15) X loc ∧ Below u.heap A B X

theorem resolveChildren_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (active : Access v s A B) :
    ∃skip u,resolveChildren.Runs s u (work v skip+extra v+1) (s.size+volume v) ∧
      Resolved v w s u skip ∧ Attached v u A B := by
  obtain ⟨skip,a,loc,first,src⟩ := lower_runs pending passed.occurrence passed.thread pkt
  obtain ⟨t,X,wiring,low,part,below⟩ := traverse_runs pending passed src active
  obtain ⟨b,send,heap,carry,slot,arg,front⟩ := routing_runs pending low passed
  obtain ⟨u,name,second,high⟩ := upper_runs pending low heap slot arg front
  have sz : b.size=t.size := congrArg (fun h : Rows 9 => h.keys.card) heap
  have left := low.size
  rw [v.lower.2.1,v.lower.2.2.2.2] at left
  have right := high.size
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at right
  have stable := carry.saved high.saved
  refine ⟨skip,u,(Routine.seq_runs 0 first
    (Routine.seq_runs 0 wiring (Routine.seq_runs 0 send second))).mono ?_ ?_,
    ⟨pending,low.receipt,?_,t,b,loc,name,low,heap,high,stable⟩,X,loc,?_,
    through_upper pending low heap high part below⟩
  · unfold work;omega
  · have bound := first.output_size
    unfold volume
    omega
  · unfold volume;omega
  rw [stable.reply];exact lower_through pending low heap high part

theorem Below.same (old : Below H A B X)
    (xs : Merger.Physical.Chain H 1 X) (ys : Merger.Physical.Chain H 1 Y)
    (same : head X=head Y) : Below H A B Y := by
  have ids := Compact.same_ids xs ys same
  intro y hy
  have mem := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) hy
  rw [←ids] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  have pt := Merger.Physical.SourceSplice.shell_same
    (Merger.Physical.SourceSplice.Chain.hasPayload xs hx)
    (Merger.Physical.SourceSplice.Chain.hasPayload ys hy) eq
  obtain ⟨e,z,hz,seen,data⟩ := old _ hx
  exact ⟨e,z,hz,seen.trans pt,eq ▸ data⟩

open RecordFields

theorem resolve_growing : Growing resolveChildren := by
  have sub : Growing call := wake_effect.seq (growing_arena.bank 6) 0
  exact sub.seq (growing.seq ((script_effect true _ _).seq sub _) _) _

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
