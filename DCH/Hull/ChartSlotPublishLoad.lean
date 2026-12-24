module

public import DCH.Hull.ChartSlotPublishSave
import Mathlib.Tactic

/-! Compute the chunk size on the machine from the epoch level and install the queue, release head and cuts in the writer registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


def copyBudget : Note := assign (.copy 7 25)
def prepareReports : Code37 := .seq 0 (saveRanks.code 0)
  (.seq 0 (Blocks.parameters.bank 25) (copyBudget.code 0))

structure Bookends (c : Config) (w : Rows 6) (fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row)
    (s : Desk) : Prop where
  top : Writer.Boundary c w fb (s.reg 35) .top
  bottom : Writer.Boundary c w fb (s.reg 36) .bottom

set_option maxRecDepth 4096 in
theorem prepareReports_runs {A : Finset ℕ} (s : Desk) (big : 256≤j) (level : Header.Level (s.reg 5) j)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) (rel : Release w (s.reg 25))
    (ends : Bookends c (Buckets.PairPage.mask w A) fb s) :
    ∃t,prepareReports.Runs s t (48*(j+1)+21) s.size ∧ Shelved s t ∧
      Writer.Space (Writer.core (writerBank t)) w frame ∧
      Writer.Context c (Buckets.PairPage.mask w A) fb (rankBudget j) (writerBank t) ∧ t.reg 21=s.reg 19 := by
  let a := savedRanks s
  obtain ⟨save,hold⟩ := shelved s
  obtain ⟨b,run,heap,vals,_⟩ := Blocks.parameters_runs (a.base (R:=12) (K:=25)) level big
  let u : Desk := b.extend (a.extra (R:=12) (K:=25))
  have bank := Blocks.parameters.bank_runs (a.extra (R:=12) (K:=25)) run
  rw [Store.extend_base] at bank
  let t := u.put 25 (u.reg 7)
  have ev : copyBudget.exec u=some t := rfl
  have full := Routine.seq_runs 0 save (Routine.seq_runs 0 bank (copyBudget.sound 0 ev).1)
  have size : u.size≤s.size := run.output_size
  refine ⟨t,full.mono ?_ ?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨heap.trans eq,dis,rel⟩,⟨ends.top,ends.bottom,vals.ranks⟩,rfl⟩
  · change 18+1+(48*(j+1)+1+1)≤_
    omega
  · exact max_le le_rfl (max_le le_rfl size)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
