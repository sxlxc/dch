module

public import DCH.Hull.ChartSlotGroveIndexIssued
public import DCH.Hull.ChartSlotGroveParent
import Mathlib.Tactic

/-! The parent can use anchor lookups instead of traversing either child hull. -/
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

def Fresh (v : Layer hs ranks d p H) (s : Store 16 9) (P Q : List Vertex) (first : Word) :=
  let low := v.pair.fork.lowerCache
  Feed s.heap low.a low.b P Q p v.side (packet v.chosen.lines p) first

def Backing (v : Layer hs ranks d p H) (t : Store 16 9) (loc : Point → ℕ) (P Q : List Vertex) :=
  let low := v.pair.fork.lowerCache
  ∃xs ys,Compact.Stored d v.pair.fork.childDir low.l low.r xs ys v.after loc t.heap ∧
    Anchors t.heap xs ys P Q

theorem lower_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skipped t loc,indexedCall.Runs (s.put 15 first) t
      (Prepare.cost v.before input_ report_ skipped+11*(input_).length+15)
      (s.size+2*(input_).length+(report_).length) ∧
      Lower v s t skipped loc ∧ Backing v t loc P Q := by
  have entry := lower_fields pending _ v.middle
  rw [v.py] at entry
  obtain ⟨ns,apart⟩ := low_names pending passed.thread
  obtain ⟨legal,eq,away,dis,replies⟩ := v.lower
  rw [←eq] at dis replies
  have addr := pending.forward.header.trans (congrArg some passed.level.symm)
  obtain ⟨skip,t,loc,run,done_,stored⟩ := indexedCall_runs (I:=v.before) s pending.lower_ready rfl pending.lower_clean
    v.lower_bases ns apart passed.occurrence entry pkt (fun _ hit => (v.fresh hit).2.2.2)
    legal away dis feed addr (List.mem_map_of_mem v.middle) v.lower_private
  rw [←replies]
  rw [eq] at stored
  exact ⟨skip,t,loc,run,done_,stored⟩

/-- Match the private cache and its anchors to the exact intermediate
heap between the two calls. -/
def Anchored (v : Layer hs ranks d p H) (w : Word) (s u : Store 16 9)
    (skip : List Point) (P Q : List Vertex) :=
  ∃a t b : Store 16 9,∃loc name X,Lower v s t skip loc ∧ b.heap=t.heap ∧
    Upper v b u name ∧ Carry v w (t.reg 0) u ∧
    Backing v a loc P Q ∧ Scanned a.heap t.heap X

def resolve : Routine 16 9 :=
  .seq 0 indexedCall (.seq 0 traverse (.seq 0 (routing.code 0) call))

theorem resolve_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skip u,resolve.Runs (s.put 15 first) u
      (work v skip+11*(input_).length+21*(report_).length+29) (s.size+volume v) ∧
      Resolved v w s u skip ∧ Attached v u P Q ∧ Anchored v w s u skip P Q := by
  obtain ⟨skip,a,loc,lower,src,xs,ys,stored,anchors⟩ := lower_runs pending passed pkt feed
  obtain ⟨X,piece⟩ := lower_piece src
  obtain ⟨t,wiring,low,part,below,scan⟩ := traverse_runs src piece (hops stored anchors piece)
  obtain ⟨b,send,heap,carry,slot,arg,front⟩ := routing_runs pending low passed
  obtain ⟨u,name,second,high⟩ := upper_runs pending low heap slot arg front
  have sz : b.size=t.size := congrArg (fun h : Rows 9 => h.keys.card) heap
  have left := low.size
  rw [v.lower.2.1,v.lower.2.2.2.2] at left
  have right := high.size
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at right
  have stable := carry.saved high.saved
  refine ⟨skip,u,(Routine.seq_runs 0 lower
    (Routine.seq_runs 0 wiring (Routine.seq_runs 0 send second))).mono ?_ ?_,
    ⟨pending,low.receipt,?_,t,b,loc,name,low,heap,high,stable⟩,
    ⟨X,loc,?_,through_upper pending low heap high part below⟩,
    a,t,b,loc,name,X,low,heap,high,stable,⟨xs,ys,stored,anchors⟩,scan⟩
  · unfold work;omega
  · have bound := lower.output_size
    unfold volume
    omega
  · unfold volume;omega
  rw [stable.reply];exact lower_through pending low heap high part

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
