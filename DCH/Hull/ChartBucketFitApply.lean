module

public import DCH.Hull.ChartBucketFitBatch
public import DCH.Hull.ChartBucketFitResume
public import DCH.Hull.ChartBucketRenewInstall
import Mathlib.Tactic

/-! Keep the root table usable across retirement and the complete
actual and canonical publication pass. Only the batch reports carry
new canonical keys. The installation may allocate scratch records
independently of the root table. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

variable {N M time : ℕ} {rs : List Sentinels.Symbolic.Report}
    {ticket : Point→ℕ} {ids : List ℕ} {head : Word} {s' t' : Stream.Mem}

theorem fields (input : Stream.Input c source fb ticket head rs)
    (keep : Preserves source q) : Stream.Keys c q source fb head rs := by
  induction rs generalizing head with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨j,row,rfl,rd,keys,_,tail⟩ := input
    exact ⟨j,row,rfl,keep _ _ rd,keys,ih tail⟩

theorem Ready.applied (old : Ready c m h (Stream.inserted c epoch rs) fb source z a w)
    (input : Stream.Input c source fb ticket head rs)
    (done : Renew.Applied M c epoch (frozen c m h) fb ids ticket rs h k m b e' w time head) :
    Ready (atExtra c e') b k (Stream.actual c epoch ids ticket rs) fb source z a w := by
  have mv : Motion c m h (Stream.inserted c epoch rs) fb source z a w e' b k
      (Stream.actual c epoch ids ticket rs) :=
    ⟨old,done.transition,by rw [←Stream.actual_eq,Payload.tree]⟩
  exact mv.ready done.state (done.catalog source old.keys_ (fields input old.payload))

theorem Ready.installed (old : Ready c m s'.heap (Stream.inserted c epoch rs) fb source z a w)
    (input : Stream.Input c source fb ticket (s'.reg (Stream.high 0)) rs)
    (done : Stream.Installed N c epoch (frozen c m s'.heap) fb ids ticket rs s' t' m b e' time) :
    Ready (atExtra c e') b t'.heap (Stream.actual c epoch ids ticket rs) fb source z a w := by
  have mv : Motion c m s'.heap (Stream.inserted c epoch rs) fb source z a w e' b t'.heap
      (Stream.actual c epoch ids ticket rs) :=
    ⟨old,done.completed.step,by rw [←Stream.actual_eq,Payload.tree]⟩
  exact mv.ready done.state (done.completed.catalog source old.keys_ (fields input old.payload))

theorem Ready.continuation (old : Ready c m h epoch fb source z a w) :
    Continuation c c source (frozen c m h) fb := by
  have eq : reopen c z.1=c := by unfold reopen;rw [←old.ptr]
  have done := resume (root:=z.1) (Continuation.id c source fb) old.payload
  rw [eq] at done
  exact done

theorem install_runs (large : 256≤c.exponent) (s : Stream.Mem)
    (old : Ready c m s.heap (Stream.inserted c epoch rs) fb source z a (s.reg (Stream.high 2)))
    (root : s.reg (Stream.high 1)=c.root)
    (gone : Packet.LineStack c source (Stream.oldLines s) ids.reverse)
    (born : Stream.Input c source fb ticket (s.reg (Stream.high 0)) rs)
    (logical : Stream.Legal c epoch ids ticket rs) :
    ∃t b e time,Stream.transaction.Runs s t time (Stream.maximum c s.heap m ids rs) ∧
      Stream.Installed NavigationCompare.clock c epoch (frozen c m s.heap) fb ids ticket rs s t m b e time ∧
      Ready (atExtra c e) b t.heap (Stream.actual c epoch ids ticket rs) fb source z a (s.reg (Stream.high 2)) := by
  have resume := old.continuation
  obtain ⟨t,b,e,time,run,done⟩ := Stream.install_runs large s old.archive old.stable root
    (resume.gone _ _ gone) (resume.born _ _ _ born) logical
  exact ⟨t,b,e,time,run,done,old.installed born done⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
