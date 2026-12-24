module

public import DCH.Hull.ChartEpochTicketResident
public import DCH.Hull.ChartSlotPublishService
public import DCH.Parametric.BucketRestrict
import Mathlib.Tactic

/-! An edit's external frame includes the caller and all rows of the ticket and roster directories. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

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

structure Bank.Kept (Y : Bank W) (s t : Memory K 6) : Prop where
  primary : ∀i,t.extra (Y.saved i)=s.extra (Y.saved i)
  tree : ∀i,t.extra (W.bank i)=s.extra (W.bank i)
  count : t.extra W.header.live=s.extra W.header.live
  points : t.extra W.header.points=s.extra W.header.points

theorem Scratch.Fixed.kept (regs : S.Fixed s t) : Y.Kept s t :=
  ⟨fun i => regs _ (fun n => S.ranks n i),fun i => regs _ (fun n => S.tickets n i),
    regs _ S.count,regs _ S.points⟩

theorem Bank.Kept.handles (regs : Y.Kept s t) (h k : Rows 6) :
    Retained (Y.view ⟨s.extra,h⟩) (Y.view ⟨t.extra,k⟩) := by
  have same := regs.primary
  exact ⟨by funext i;fin_cases i
            · exact same 5
            · exact same 10
            · exact same 12
            · exact same 13
            · exact same 14
            · exact same 25,same 35,same 36,same 37⟩

theorem Tracked.live (old : Tracked W a v addr td m) (l) (hit : l∈td.area ∨ l∈v.live) :
    l∈m.heap.keys :=
  hit.elim (fun h => old.indexed.index.areaKeys h) (fun h => old.roster.rows.allocated h)

theorem Tracked.survive (old : Tracked W a v addr td ⟨s.extra,h⟩) (regs : Y.Kept s t)
    (read : ∀l,l∈td.area ∨ l∈v.live → k.lookup l=h.lookup l) :
    Tracked W a v addr td ⟨t.extra,k⟩ := by
  have prev := old.indexed
  have index := prev.index.move (k:=k) (fun l hit => read l (.inl hit))
  have tree := regs.tree
  refine ⟨?_,?_,⟨?_,old.roster.chain,old.roster.nodup⟩,regs.points.trans old.first,
    ⟨index,prev.unique,prev.matches_,prev.separate,prev.names⟩,
    old.book.transfer index (tree 0) (tree 16) (tree 17)⟩
  · change Header.Level (t.extra W.header.level) _
    rw [←Y.level,regs.primary,Y.level];exact old.level
  · change Header.Count (t.extra W.header.live) _
    rw [regs.count];exact old.count
  · intro l hl
    obtain ⟨row,rd,args⟩ := old.roster.rows _ hl
    exact ⟨row,(read _ (.inr hl)).trans rd,args⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
