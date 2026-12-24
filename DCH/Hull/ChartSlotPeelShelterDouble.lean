module

public import DCH.Hull.ChartSlotPeelShelterOnline
import Mathlib.Tactic

/-! Both calls use the resident links. No scan of the previously visible chain is charged or executed. -/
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
theorem warmLower_runs {shortcut : Bool} (safe : shortcut=true → report_=[]) (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃skipped t loc,(warmCall shortcut).Runs (s.put 15 first) t
      (warmCost input_ report_ (Compact.Zig.Trim.chargedList shortcut skipped))
      (s.size+2*(input_).length+(report_).length) ∧
      Lower v s t skipped loc ∧ Backing v t loc P Q := by
  have entry := lower_fields pending _ v.middle
  rw [v.py] at entry
  obtain ⟨legal,eq,away,dis,replies⟩ := v.lower
  rw [←eq] at dis replies
  have addr := pending.forward.header.trans (congrArg some passed.level.symm)
  obtain ⟨skip,t,loc,run,done_,stored⟩ := warmCall_runs (I:=v.before) s pending.lower_ready rfl (lowStored active pending)
     passed.occurrence entry pkt (fun _ hit => (v.fresh hit).2.2.2)
    legal away dis feed addr (fun h => replies.trans (safe h)) v.lower_private
  rw [←replies]
  rw [eq] at stored
  exact ⟨skip,t,loc,run,done_,stored⟩

theorem linkedUpper_runs (active : Online v.pair) (pending : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (same : b.heap=t.heap) (slot : b.reg 0=.ptr v.x.addr)
    (arg : b.reg 1=t.reg 0) :
    ∃u name,linkedCall.Runs b u (linkedCost report_ report_ [])
      (b.size+2*(report_).length+(report_).length) ∧ Upper v b u name := by
  have entry := upper_fields pending _ v.top
  rw [v.px] at entry
  have copy : ∀i∈v.pair.fork.upper.map Merger.Physical.Cell.addr,b.heap.lookup i=s.heap.lookup i :=
    fun _ hi => (congrArg (fun a : Rows 9 => a.lookup _) same).trans
      (lower_public pending low (List.map_append .. ▸ List.mem_append_right _ hi))
  have field : Wire.word b.heap v.x.addr 3=some (.ptr (locate v.pair.fork.upperCache.entries p)) := by
    rw [Wire.word,FingerTree.Code.read,copy _ (List.mem_map_of_mem v.top)];exact entry
  have packet_ : Packet d b.heap report_ (b.reg 1) := by rw [same,arg];exact lower_packet low
  obtain ⟨legal,eq,away,dis,replies⟩ := extractor v.hit
  rw [←eq] at dis replies
  obtain ⟨skip,u,name,run,done_⟩ := linkedCall_runs b (upper_ready pending low)
    same.symm (same.symm ▸ highStored active pending low)
    slot field packet_ (fun _ hit => fresh_top hit) legal away dis v.upper_private
  have nil : skip=[] := by
    have zero := done_.receipt.limit
    change skip.length≤(UpperChain ∅).length at zero
    simpa [SingletonEdit.Upper.empty] using zero
  subst skip
  rw [replies] at run
  exact ⟨_,_,run,done_⟩



end Index
end Operand
end Prepare
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
