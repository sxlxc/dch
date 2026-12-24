module

public import DCH.Hull.ChartSlotGroveBank
public import DCH.Merger.Machine.ScanPivotNativeSuspendDispatch
import Mathlib.Tactic

/-! Resolve a parent occurrence using its resident handle table, including lazy activation, side dispatch and a receipt for opposite-side visits. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


def call : Routine 16 9 := .seq 0 wake (Zig.Trim.arena.bank 6)

def cost (I : Inputs) (L report skipped : List Point) :=
  36*I.visible.length+1222+357*L.length+371*report.length+320*skipped.length

structure Issued (D : JoinDelete.Physical.Directory) (s t : Store 16 9)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (I : Inputs) (d : Bool)
    (p : Point) (L skipped : List Point) (loc : Point → ℕ) : Prop where
  receipt : Zig.Trim.Receipt I d p L skipped
  saved : Saved s t
  frame : ∀i∈s.heap.keys,i∉owned dir l r A B es → t.heap.lookup i=s.heap.lookup i
  coords : ∀c,Base s.heap c → Base t.heap c
  size : t.size=s.size+2*L.length+(I.report (I.replace d p L)).length
  owned : OutputOwned (sector s) (sector t) dir l r A B es
  outcome : ∃u : Local,u.heap=publicFields s.heap I (locate es) ∧
    Compact.ArenaResult D u (sector t) dir l r A B es I d p L (locate es) loc

theorem private_addr (ready : Ready m I dir l r A B es) (hi : i∈I.visible.map (locate es)) :
    i∈owned dir l r A B es := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
  obtain ⟨e,he,_,id⟩ := ready.item (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp hq)))
  exact List.mem_append_right _ (id ▸ List.mem_map_of_mem (f:=Item.addr) he)

local notation "fresh_" => (I.report (I.replace d p L))

theorem call_runs (s : Store 16 9) (source : Ready m I dir l r A B es) (same : m.heap=s.heap)
    (old : Clean m.heap I (locate es)) (bases : BasesFrom D A B)
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map (locate es)))
    (apart : ids.Disjoint (I.visible.map (locate es)))
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1)) (fresh : ∀q∈L,q∉I.points)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive (I.replace d p L))
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t loc,call.Runs s t (cost I L fresh_ skipped)
      (s.size+2*L.length+(fresh_).length) ∧
      Issued D s t dir l r A B es I d p L skipped loc := by
  obtain ⟨u,activate_,heap,slot_,pkt,save,rev,house⟩ := wake_runs s source same old bases ns apart
  rw [same] at heap
  have arg : (sector u).reg 0=.ptr i := slot_.trans slot
  have field : FingerTree.Code.read u.heap i 3=some (.ptr (locate es p)) := by
    rw [heap,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))];exact entry
  have transfer : Packet D u.heap L (u.reg 1) := by
    rw [heap,pkt]
    exact packet_active packet fresh (heap ▸ house)
  obtain ⟨skipped,path⟩ := Zig.Trim.receipt rev legal away dis
  have gone : p∉L := fun h => fresh p h (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  obtain ⟨v,loc,go,out,returned⟩ := Zig.Trim.arena_runs house rev rfl arg field
    transfer legal gone away dis private_ path
  have bank := Zig.Trim.arena.bank_runs (hold u) go
  unfold sector hold at bank
  rw [Store.extend_base] at bank
  have order : u.heap.keys=s.heap.keys := by rw [heap];simp [publicFields]
  have sz : (sector u).size=s.size := congrArg Finset.card order
  refine ⟨skipped,v.extend (hold u),loc,(Routine.seq_runs 0 activate_ bank).mono ?_ ?_,
    path,save.trans ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,sector u,heap,?_⟩
  · unfold cost;omega
  · change max s.size ((sector u).size+2*L.length+(fresh_).length)≤_
    omega
  · intro i hi outside
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (show i∈s.heap from hi)
    have frame := out.frame i (show i∈u.heap.keys from order.symm ▸ hi) outside
    change v.heap.lookup i=u.heap.lookup i at frame
    rw [heap] at frame
    exact frame.trans ((protect lk (fun h => outside (private_addr source h))).trans lk.symm)
  · rintro c ⟨pt,at_,x,y⟩
    apply out.coords
    have base : c.base∉I.visible.map (locate es) := by
      intro hit
      obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
      have primary := (house.1.point hq).1
      rw [heap,id,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))] at primary
      simp [FingerTree.Code.read,at_,x] at primary
    change Base u.heap c
    rw [heap]
    exact ⟨_,protect at_ base,x,y⟩
  · rw [←sz];exact out.size
  · unfold sector;rw [Store.base_extend]
    intro ys hd ch j hj
    have present := returned ys hd ch j hj
    change j∉u.heap.keys ∨ _ at present
    rw [order] at present
    exact present
  · unfold sector;rw [Store.base_extend];exact out


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
