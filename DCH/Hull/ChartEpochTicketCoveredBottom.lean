module

public import DCH.Hull.ChartEpochTicketHidden
public import DCH.Hull.ChartEpochTicketCoveredPass
import Mathlib.Tactic

/-! Retrieve and retire a bottom ticket, and deliver the two commands together with all promoted trees and the protected secondary image. -/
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

open Slot.Primary.Grove (Cover)

set_option maxRecDepth 4096 in
theorem Bank.Staged.erase_bottom {A : ArchiveRows} {keep fresh : BlockImage j → Prop}
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (miss alt : Routine 37 6) (rule : Retiring a p big live keep fresh) (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff W.erase (Y.branchCases miss alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A fresh ∧
      (∀i∈c.area f,after.lookup i=h.lookup i) := by
  obtain ⟨v,addr,d,entry,_⟩ := prior.equipped.ready
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := W.erase_detail s eq dis entry p big live arg
  obtain ⟨q,read_,same,regs,_⟩ := recover_runs t heap output
  have ok : Passed.Covered Y a p q k frame c f scope A keep :=
    ⟨same.trans heap,away,s,h,t,eq,dis,prior,arg,run.mono le_rfl (Nat.le_add_right ..),pres,same,regs⟩
  obtain ⟨r,after,go,stored,sep,keep,reg_,kept⟩ := Passed.bottom_runs big live miss alt rule bottom ok
  have full := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ go)
  have := run.output_size
  have := read_.output_size
  refine ⟨_,_,full.mono (by omega) (by omega),stored,sep,
    fun i off tree live points arena => (keep i off).trans (by rw [regs];exact pres i tree live points arena),
    reg_,?_⟩
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,_,_,fleet,_⟩ := prior
  obtain ⟨l,z,i,eq',dis',_,ext,_⟩ := W.erase_ticket s eq dis start p big live arg run
  have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
  subst l
  intro i hi
  exact (kept i hi).trans (ext.outside i (fleet.joint.live hi)
    (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
    (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1

theorem Retiring.original (a : State hs hp j) (p : Point) (big live) :
    Retiring a p big live (BlockImage.satisfies (Cover a))
      (BlockImage.satisfies (Cover (a.erase p big live).ret)) := by
  intro im roots
  refine ⟨Slot.Primary.Grove.original a,⟨.start a,roots⟩,?_⟩
  intro k z M next _ after_ i hi
  have present := after_.2 i hi
  unfold Owner.retireArchive at present
  by_cases he : i=Slot.target a p live
  · subst i
    rw [Function.update_self] at present
    exact present
  rw [Function.update_of_ne he] at present
  change Slot.Primary.Grove.Rooted _ _ _ _ _ ((a.erase p big live).ret.data.frame.epoch.head.blocks.get i)
  rw [(Slot.erase_order a p big live).2.2 _ he]
  exact present

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
