module

public import DCH.Hull.ChartBucketRisePatchTicketProgram
import Mathlib.Tactic

/-! Return the primary bank, the query index and the mutable editor from the same driver trace. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}


variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity


def finish := Routine.seq (port 0) (driver fitted).program (resume wires).code

structure Stored (a : State hs baseHeap j) (s : Work 105) (own rest frame : Rows 6)
    (c : Config) (f : Fleet) (A : ArchiveRows) (q : Rows 6) (fb : FallbackRow)
    (keep : BlockImage j → Prop) : Prop where
  heap : s.heap=own ∪ (rest ∪ frame)
  dis : own.Disjoint (rest ∪ frame)
  ext : rest.Disjoint frame
  serving : Serving a s (own ∪ rest) c f A
  housed : bank.Housed a ⟨s.extra,own ∪ rest⟩ c f A (Shared own q keep)
  stop : s.extra (bank.saved 19)=.nil
  degree_ : s.extra (degreeLane 105)=.scalar ((degree j:ℕ):ℝ)
  archive : Archive c own f a.data.idx (frozen c f own) fb
  small : (frozen c f own).keys ⊆ A.rows.keys
  cut : A.fallback=some fb
  saved : Preserves q (frozen c f own)
  editor : Available c f s.heap (rest ∪ frame) a.data.idx fb q (s.extra (operand 105 2))

theorem Stored.endpoint
    (old : Stored a s own rest frame c f A q fb keep)
    (live : a.data.idx.tree.root≠.empty) :
    Endpoint c f s.heap (rest ∪ frame) a.data.idx fb q (s.extra (operand 105 2)) := by
  cases old.editor with
  | initial _ _ _ empty => exact False.elim (live empty)
  | resume ready => exact ready

set_option maxRecDepth 4096 in
theorem Pending.restart
    (old : Pending a a.data.idx [] s own rest frame c f A q fb keep) :
    Stored a (resumed wires s) own rest frame c f A q fb keep := by
  obtain ⟨house,stop⟩ := old.registry.resume_with
  have same (i : Fin 7) := resumed.keep wires s (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  have degree_ := resumed.keep wires s (degreeLane 105)
    (JournalAdapter.InPlace.away (Fin.natAdd 39 (65 : Fin 66)))
  exact ⟨old.heap,old.dis,old.ext,⟨house.active,(same 1).trans old.root,by rw [same];exact old.index⟩,
    house,stop,degree_.trans old.degree_,old.archive,old.small,old.cut,old.static,
    by rw [same];exact old.editor⟩

set_option maxRecDepth 4096 in
theorem Pending.finish_runs
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (ok : Plan a c idx cs)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t next d g B work,
      finish.Runs s t work (s.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a t next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      Buckets.Continuation c d q q fb ∧
      work+d.potential g a.data.idx≤c.potential f idx+additional M a c idx cs+
        (rate N M+21)*out.time+8 := by
  obtain ⟨t,next,d,g,B,work,run,done,_,cont,paid⟩ := old.program_runs limit compareTime large ok
  rw [←last] at done paid
  have complete := Routine.seq_runs (port 0) run (resume_runs wires t)
  exact ⟨_,next,d,g,B,_,complete.peak_by_time,by rw [Finmap.union_assoc];exact done.heap,
    done.external,done.restart,done.layer,cont,by omega⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
