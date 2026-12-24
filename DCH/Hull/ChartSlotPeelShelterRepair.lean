module

public import DCH.Hull.ChartSlotPeelShelterDouble
import Mathlib.Tactic

/-! Indexed repair, publication, and vertical links using just the installed neighboring links. -/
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
def fastResolve (shortcut : Bool) : Routine 16 9 :=
  .seq 0 (warmCall shortcut) (.seq 0 traverse (.seq 0 (routing.code 0) linkedCall))

theorem fastResolve_runs {shortcut : Bool} (safe : shortcut=true → report_=[]) (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skip u,(fastResolve shortcut).Runs (s.put 15 first) u
      (2356+368*(input_).length+1120*(report_).length+320*(Compact.Zig.Trim.chargedList shortcut skip).length) (s.size+volume v) ∧
      Resolved v w s u skip ∧ Attached v u P Q ∧ Anchored v w s u skip P Q := by
  obtain ⟨skip,a,loc,lower,src,xs,ys,stored,anchors⟩ := warmLower_runs safe active pending passed pkt feed
  obtain ⟨X,piece⟩ := lower_piece src
  obtain ⟨t,wiring,low,part,below,scan⟩ := traverse_runs src piece (hops stored anchors piece)
  obtain ⟨b,send,heap,carry,slot,arg,front⟩ := routing_runs pending low passed
  obtain ⟨u,name,second,high⟩ := linkedUpper_runs active pending low heap slot arg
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
  · simp only [warmCost,linkedCost,List.length_nil]
    omega
  · have bound := lower.output_size
    unfold volume
    omega
  · unfold volume;omega
  rw [stable.reply];exact lower_through pending low heap high part

def fastProgram (shortcut : Bool) : Routine 16 9 := .seq 0 (.seq 0 (fastResolve shortcut) patch) ReturnLinks.code

def fastCost (v : Layer hs ranks d p H) (skip : List Point) :=
  2503+368*(packet v.chosen.lines p).length+1183*(packet v.lines p).length+320*skip.length

open ReturnLinks in
theorem fastProgram_runs {shortcut : Bool} (safe : shortcut=true → report_=[]) (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skipped c,(fastProgram shortcut).Runs (s.put 15 first) c
      (fastCost v (Compact.Zig.Trim.chargedList shortcut skipped))
      (s.size+volume v) ∧ Complete v w s c skipped P Q ∧
      RepairedCaches v w s c skipped P Q := by
  obtain ⟨skip,u,first,res,arg,index⟩ := fastResolve_runs safe active pending passed pkt feed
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
  · unfold fastCost;omega
  exact max_le (max_le le_rfl first.output_size)
    (le_trans last.output_size first.output_size)




end Index
end Operand
end Prepare
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
