module

public import DCH.Hull.ChartSlotPublishLoad
import Mathlib.Tactic

/-! Prepare, expand and return to the rank controller. The output is a physical list of complete commands. -/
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


def publishReports : Code37 := .seq 0 prepareReports
  (.seq 0 (Writer.expand.bank 11) (returnRanks.code 0))

set_option maxRecDepth 4096 in
theorem publishReports_runs {A : Finset ℕ} {changes : List Native.Change} (s : Desk) (big : 256≤j)
    (ok : Occupied v d db ids (ports s) m w frame H mate) (live : A ⊆ w.keys)
    (ends : Bookends c (Buckets.PairPage.mask w A) fb s)
    (inbox : Writer.InboxOn A c w (s.reg 19) changes) :
    let n := (changes.map Writer.volume).sum
    ∃t k,publishReports.Runs s t (48*(j+1)+228*n+62) (s.size+6*n) ∧
      Waiting v d db ids (handles (ports t)) m k H mate ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Preserves w k ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      Writer.Ready c (Buckets.PairPage.mask k A) fb (t.reg 19) (changes.map (Native.asCall (rankBudget j) c.tag)) := by
  obtain ⟨u,first,keep,room,ctx,head_⟩ := prepareReports_runs s big ok.state.ready.level
    ok.start.data.union ok.start.data.disjoint ok.start.data.release ends
  rw [←head_] at inbox
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨a,k,run,finish,ext,data⟩ := Writer.expand_runs (writerBank u)
    ⟨room.heap,room.apart,room.release,live⟩ ctx pos inbox
  let b : Desk := a.extend (u.extra (R:=26) (K:=11))
  have shelf : Shelved s b :=
    ⟨keep.level,keep.root,keep.lo,keep.hi,keep.rel,keep.top,keep.bottom⟩
  have bank := Writer.expand.bank_runs (u.extra (R:=26) (K:=11)) run
  unfold writerBank at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 first (Routine.seq_runs 0 bank (restored b))
  have size : u.size≤s.size := first.output_size
  have cap : b.size≤u.size+6*(changes.map Writer.volume).sum := run.output_size
  refine ⟨restoredRanks b,k,full.mono (by omega) ?_,ok.resume ext finish.release shelf.saved,
    finish.heap,finish.apart,ext,shelf.top,shelf.bottom,data⟩
  change max s.size (max (u.size+_) b.size)≤_
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
