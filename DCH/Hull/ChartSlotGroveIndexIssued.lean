module

public import DCH.Hull.ChartSlotGroveIndexFeed
import Mathlib.Tactic

/-! Pass the actual child pointer through activation, reopen the parent from its interrupted occurrence and call indexed Replace. -/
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
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}

def supply : Script 16 9 := ops [.assignment (.copy 15 8),.read 0 2 15]
def indexedCall : Routine 16 9 :=
  .seq 0 (.seq 0 wake (supply.code 0)) (Zig.Trim.indexedArena.bank 6)

theorem supply_runs (u : Store 16 9) (arg : u.reg 0=.ptr i)
    (addr : FingerTree.Code.read u.heap i 2=some (s.reg 15))
    (save : Saved (s.put 15 first) u) :
    ∃b,(supply.code 0).Runs u b 4 u.size ∧ b.heap=u.heap ∧ b.reg 8=first ∧
      b.reg 0=u.reg 0 ∧ b.reg 1=u.reg 1 ∧ Saved s b := by
  let b := (u.put 8 first).put 15 (s.reg 15)
  obtain ⟨_,lk,eq⟩ := Option.map_eq_some_iff.mp addr
  have ev : supply.exec u=some b := by
    have held : u.reg 15=first := save.2.2.2
    simp [supply,ops,Script.exec,Atom.exec,Assignment.eval,arg,held,lk,eq,Store.put,b]
  exact ⟨b,(supply.sound 0 ev).1,rfl,rfl,rfl,rfl,save.1,save.2.1,save.2.2.1,rfl⟩

local notation "fresh_" => (I.report (I.replace d p L))

theorem indexedCall_runs (s : Store 16 9) (source : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es) (same : m.heap=s.heap)
    (old : Clean m.heap I (locate es)) (bases : BasesFrom D A B)
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map (locate es)))
    (apart : ids.Disjoint (I.visible.map (locate es)))
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1)) (fresh : ∀q∈L,q∉I.points)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive (I.replace d p L))
    (feed : Feed s.heap A B P Q p d L first)
    (addr : FingerTree.Code.read s.heap i 2=some (s.reg 15)) (inside : i∈ids)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t loc,indexedCall.Runs (s.put 15 first) t (cost I L fresh_ skipped+11*L.length+15)
      (s.size+2*L.length+(fresh_).length) ∧
      Issued D s t dir l r A B es I d p L skipped loc ∧
      ∃xs ys,Compact.Stored D dir l r xs ys (I.replace d p L) loc t.heap ∧
        Operand.Index.Anchors t.heap xs ys P Q := by
  obtain ⟨a,activate_,oldHeap,arg0,arg1,kept,active,prior⟩ := wake_runs (s.put 15 first) source same old bases ns apart
  have entryArg : a.reg 0=.ptr i := arg0.trans slot
  rw [same] at oldHeap
  have pointer : FingerTree.Code.read a.heap i 2=some (s.reg 15) := by
    rw [oldHeap,PaperReplace.public_frame _ _ _ _ _ (.inl (apart inside))]
    exact addr
  obtain ⟨u,send,hp,src,a0,a1,save⟩ := supply_runs a entryArg pointer kept
  have heap := hp.trans oldHeap
  have slot_ : u.reg 0=s.reg 0 := a0.trans arg0
  have pkt : u.reg 1=s.reg 1 := a1.trans arg1
  rw [←hp] at active prior
  have rev := active
  have house := prior
  have arg : (sector u).reg 0=.ptr i := slot_.trans slot
  have field : FingerTree.Code.read u.heap i 3=some (.ptr (locate es p)) := by
    rw [heap,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))];exact entry
  have transfer : Packet D u.heap L (u.reg 1) := by
    rw [heap,pkt]
    exact packet_active packet fresh (heap ▸ house)
  obtain ⟨skipped,path⟩ := Zig.Trim.receipt rev legal away dis
  have gone : p∉L := fun h => fresh p h (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  obtain ⟨v,loc,go,out,returned,attached⟩ := Zig.Trim.indexedArena_runs house rev rfl arg field
    transfer legal gone away dis private_ (feed.positions fresh src heap house) path
  have bank := Zig.Trim.indexedArena.bank_runs (hold u) go
  unfold sector hold at bank
  rw [Store.extend_base] at bank
  have order : u.heap.keys=s.heap.keys := by rw [heap];simp [publicFields]
  have sz : (sector u).size=s.size := congrArg Finset.card order
  have pre := Routine.seq_runs 0 activate_ send
  refine ⟨skipped,v.extend (hold u),loc,(Routine.seq_runs 0 pre bank).mono ?_ ?_,
    ⟨
    path,save.trans ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,sector u,heap,?_⟩,attached⟩
  · unfold Prepare.cost;omega
  · have amount : a.size=s.size := by simp [Store.size,oldHeap,publicFields]
    change max (max s.size a.size) ((sector u).size+2*L.length+(fresh_).length)≤_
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
