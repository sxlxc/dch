module

public import DCH.Hull.ChartSlotGroveIndexWalk
public import DCH.Machine.Untouched
import Mathlib.Tactic

/-! Receive the replacement and initialize its anchors before the ordinary edit. The passed operand begins in register eight. -/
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


namespace Write
open Merger.Physical.BridgeCode (assign)
variable {a b c₀ : LocalStore}

variable {dir ll rr cost peak : ℕ} {edited : Bool}
theorem clone_keeps (run : clone.Runs a b cost peak) : b.reg 8=a.reg 8 := by
  obtain ⟨last,_,path⟩ := run
  exact trace_reg 8 path (static_reg ForkPath.Borrowed.blocks 8 (by decide))

def copy : Routine 10 9 := .seq 0 clone bind

theorem copy_runs (ready : Merger.Physical.SharedHandle.Creation.Ready m I dir ll rr P Q entries)
    (same : a.heap=m.heap)
    (arg : a.reg 0=.ptr (locate entries p)) (header : a.reg 9=.ptr dir)
    (pkt : Packet d a.heap ls (a.reg 1)) (source : a.reg 8=nextAt (ids Y) hi)
    (lines : Links a.heap 1 (ids Y) hi) (points : Y.map Merger.Physical.Cell.point=ls)
    (edited : Bool) :
    ∃ (b : LocalStore) (xs : List Vertex),
      copy.Runs a b (19*ls.length+14) (a.size+ls.length) ∧
      Merger.Physical.Native.OpenInput m ⟨b.reg,b.heap⟩ xs (xs.map (fun z => (z.point,z.base)))
        I dir ll rr P Q entries edited p ls ∧
      (∀c∈xs,c.base=d.base c.point) ∧ (∀c∈xs,Wire.word b.heap c.addr 5=some .nil) ∧
      b.size=a.size+ls.length ∧ Aligned b.heap xs Y := by
  obtain ⟨u,xs,run,data,bases,blank,size⟩ := receive ready same arg header pkt edited
  have order := data.source.trans points.symm
  have old : Extends a.heap u.heap := same.symm ▸ data.ext
  obtain ⟨b,store,keep,frame,index⟩ := bind_runs data.head ((clone_keeps run).trans source)
    (forward data.chain) (Merger.Physical.SourceSplice.Extends.links old lines) data.chain.nodup order
  have count : xs.length=ls.length := by rw [←data.source,List.length_map]
  have after_ : b.size=u.size := congrArg Finset.card frame.keys
  refine ⟨b,xs,(Routine.seq_runs 0 run store).mono (by omega) (by omega),
    ⟨ready,data.source,rfl,frame.chain data.chain,?_,data.fresh,keep.1.trans data.arg,
      keep.2.1.trans data.head,keep.2.2.trans data.root⟩,
    bases,fun c hc => (frame.field _ _ (by decide)).trans (blank c hc),after_.trans size,index⟩
  intro i row lk
  exact (frame.other _ (fun h => data.fresh i h (Finmap.mem_of_lookup_eq_some lk))).trans
    (data.ext _ _ lk)

end Write
end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
