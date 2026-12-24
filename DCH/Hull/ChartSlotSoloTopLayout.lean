module

public import DCH.Hull.ChartSlotSoloTopSim
import Mathlib.Tactic

/-! One packed execution selects the resident upper merger, emits both packets and links them. The charges cover all old-slot reads, the three allocations per point, and all subsequent traversals. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (ptr headAddr)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {L R : List Cell} {zs : List Promotion}

def Original (H : Rows 9) (root l : ℕ) (pre post L R : List Cell) (x y : Cell) :=
  Counted H root (pre++x::post) ∧ Thread H l (L++y::R) ∧
  (scope root (pre++x::post)).Disjoint (scope l (L++y::R))

theorem member {i} (src : Thread H node X) (hit : i∈scope node X) : i∈H.keys := by
  rcases List.mem_cons.mp hit with rfl | mem
  · exact read_live src.forward.1
  exact src.cells.live _ mem

theorem Prepared.off (made : Prepared H K node dir zs) {i} (mem : i∈H.keys) :
    i∉zs.map Promotion.slot++zs.map Promotion.shell := by
  intro h
  rcases List.mem_append.mp h with slot|shell
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp slot
    exact (made.fresh _ hz).1 mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp shell
  exact (made.fresh _ hz).2.1 mem

theorem Prepared.layout (made : Prepared H K node dir zs)
    (src : Original H node l pre post L R x y) : Layout K node l pre post L R x y zs := by
  refine ⟨⟨src.1.chain.extend made.more,Merger.Physical.SourceSplice.Extends.read made.more src.1.count⟩,
    src.2.1.extend made.more,src.2.2,?_⟩
  intro i hi
  exact made.off ((List.mem_append.mp hi).elim (member src.1.chain) (member src.2.1))

structure Passed (H J K M : Rows 9) (node dir l : ℕ) (pre post L R : List Cell)
    (x y : Cell) (xs : List Cell) (zs : List Promotion) : Prop where
  original : Original H node l pre post L R x y
  made : Prepared H J node dir zs
  ordered : zs.map Promotion.child=xs
  active : Patch.Installed J K node pre post (above zs) x
  source : Spliced K M l L R (aside zs) y

def upper : Routine 18 6 := .seq 0 (Lift.program issue) (Lift.program applyBoth)

variable {old child : ℕ} {m frame : Rows 6} {mate : ℕ → ℕ} {a : Lift.Host 16}
  {before after_ : List Cell}

theorem upper_runs (ready : Lift.Start a m frame H mate)
    (src : Interval H old child before after_ xs) (site : Site H old node x.addr dir l y.addr)
    (data : Original H node l pre post L R x y)
    (arg : a.reg 2=.ptr old) (right : a.reg 1=ptr (headAddr after_)) (head_ : a.reg 4=.ptr child) :
    ∃b k J K M next zs,upper.Runs a b (679*xs.length+1093) (a.size+6*xs.length) ∧
      Lift.Start b k frame M next ∧ Lift.Kept H m mate M k next ∧
      Passed H J K M node dir l pre post L R x y xs zs ∧ PortsOut (Lift.window b M) node x.addr post zs := by
  obtain ⟨c,z,J,f,ys,issue_,ready_,keep,made,same,active,source,opened⟩ :=
    issue_packed ready src site arg right head_
  obtain ⟨b,k,M,next,K,both,done_,more,linked,stored,ports⟩ :=
    both_packed ready_ (made.layout data) made opened active source
  have len : ys.length=xs.length := by simpa using congrArg List.length same
  rw [len] at both
  have room := issue_.output_size
  have run := Routine.seq_runs 0 issue_ both
  exact ⟨b,k,J,K,M,next,ys,run.mono (by omega) (by omega),done_,keep.trans more,
    ⟨data,made,same,linked,stored⟩,ports⟩

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
