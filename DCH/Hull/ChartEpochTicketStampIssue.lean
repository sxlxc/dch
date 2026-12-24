module

public import DCH.Hull.ChartEpochTicketCompose
public import DCH.Hull.ChartEpochTicketCleanImage
public import DCH.Hull.ChartSlotArchiveStep
import Mathlib.Tactic

/-! Ticket acquisition preserves the exact archived owner flags and exposes the register arguments for the marked insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}


open Slot.Primary.Grove (original Cover)
variable {A : ArchiveRows}


def Bank.insertStamped (Y : Bank W) := RegisterMap.program registeredMarked Y.route

theorem Bank.store_stamped (Y : Bank W) {n l : ℕ} (go : registeredMarked.Runs (Y.gather t) full n l) :
    Y.insertStamped.Runs t (Y.save t full) n l := by
  have run := RegisterMap.runs registeredMarked Y.route t.reg go
  unfold gather at run
  rw [RegisterMap.store_gather] at run
  exact run

set_option maxRecDepth 4096 in
theorem Bank.Staged.issue_stamp {past : Slot.Primary.Grove.Archived rep j}
    (entry : Y.Staged a ⟨s.extra,h⟩ c f scope A (StoredMarks a past))
    (union : s.heap=h ∪ frame) (apart : h.Disjoint frame) (p : Point)
    (big room fresh) (arg : Argument s p) :
    let b := (a.add p big room fresh).ret
    ∃u t k,
      W.add.Runs s u (Epoch.Registry.rate*(j+1)) (s.size+3) ∧
      ((recover K).code (port 0)).Runs u t 6 u.size ∧ W.Preserved s t ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ (∀i∈c.area f,k.lookup i=h.lookup i) ∧
    ∃v addr td dir table ids x w H mate r book g i,
      W.Entry b v addr td b.book ⟨t.extra,k⟩ scope ∧ i∈td.ids ∧ td.coord i=p ∧
      Holds c a dir table ids (Y.gather t) x w H mate r book g td v.live ∧
      Outside c k w book td v.live ∧
      Residents (hp:=hp) c f a.data.idx k w book td v.live ∧
      Protected A k c f w book H mate td v.live r ∧
      Slot.Primary.Grove.ArchivedForest a past dir table x H ∧
      ArchiveMarks a past dir w H mate book g ∧ Ticket c a.book (Y.gather t) w book p i := by
  obtain ⟨v,addr,d,dir,table,ids,x,w,H,mate,fb,book,g,start,old,guarded,fleet,trees,marks⟩ := entry
  obtain ⟨u,k,go,heap,away,_,preserved,_,output⟩ := W.add_detail s union apart start p big room fresh arg
  obtain ⟨t,read_,same_,regs,point⟩ := recover_runs u heap output
  obtain ⟨k',z,idx,e,i,row,l,ticket,eq,dis,post,ext,ptr,rd,link,hit,coord,read,ex⟩ :=
    W.add_ticket s union apart start p big room fresh arg go
  have same : k=k' := (Finmap.union_cancel away dis).mp (heap.symm.trans eq)
  subst k'
  have final := same_.trans heap
  have held : W.Preserved s t := by
    intro i out live points arena
    rw [regs];exact preserved i out live points arena
  have moved := old.move (Y.retain held h) final ext
  have look : t.heap.lookup l=some ticket := by
    rw [final,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read),read]
  have found : u.heap.lookup i=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let b := ((u.put (port 1) (row 0)).put (port 2) (row 1)).put (port 4) (row 4)
  have ev : (recover K).exec u=some b := by
    simp [recover,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Store.put,port_diff,ptr,found,b]
  have done_ : t=b := Epoch.Registry.same_output read_ (((recover K).sound (port 0) ev).1)
  have unchanged (i) (hi : i∈c.area f) := (ext.outside i (fleet.joint.live hi)
    (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
    (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1
  refine ⟨u,t,k,go,read_,held,final,away,unchanged,z,idx,e,dir,table,ids,x,w,H,mate,fb,book,g,l,?_,hit,coord,moved,
    (old.separate.survive ext).1,fleet.uptake ext,guarded.uptake ext,trees,marks,?_⟩
  · rw [regs];exact post
  exact moved.ticket (p:=p) post.indexed.unique hit coord (by rw [done_];exact link)
    ⟨ticket,look,ex⟩ point.argument.1 point.argument.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
