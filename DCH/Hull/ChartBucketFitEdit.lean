module

public import DCH.Hull.ChartBucketFitMaintain
public import DCH.Hull.ChartBucketDiscard
public import DCH.Hull.ChartBucketSupport
import Mathlib.Tactic

/-! A single canonical assignment includes its owner changes, the
secondary edit, density repair and publication. Retain its keys in the
part of the archive that is independent of the mutable root table. -/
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

open Write (Mem Handles nextConfig Completed)
variable {src dst : Write.Mem} {arg_ : Request} {time N : ℕ}


theorem args (old : Ready c m src.heap epoch fb source z a w) (input : Handles c source fb src arg_) :
    Handles c (frozen c m src.heap) fb src arg_ := by
  cases arg_ with
  | none => exact input
  | some v =>
    obtain ⟨active,target,pair,bounds⟩ := input
    exact ⟨active,target,Payload.pair_mono pair old.payload,Payload.pair_mono bounds old.payload⟩

theorem catalog_written (old : Ready c m src.heap epoch fb source z a w)
    (input : Handles c source fb src arg_)
    (done : Completed N c src dst m b epoch (written c epoch i arg_) i arg_ time) :
    Catalog (nextConfig c src i) source (written c epoch i arg_) fb := by
  apply Support.Catalog.write (c:=c) old.keys_ done
  intro v eq
  subst arg_
  exact input.2.2.2

theorem Ready.write (old : Ready c m src.heap epoch fb source z a w)
    (input : Handles c source fb src arg_)
    (done : Completed N c src dst m b epoch (Write.result c epoch i arg_) i arg_ time) :
    Ready (nextConfig c src i) b dst.heap (Write.result c epoch i arg_) fb source z a w := by
  unfold Write.result at done ⊢
  rw [←written_eq] at done ⊢
  have mv : Motion c m src.heap epoch fb source z a w (nextConfig c src i).extra b dst.heap
      (written c epoch i arg_) := ⟨old,done.transition,rfl⟩
  exact mv.ready (done.archived old.archive (args old input)) (catalog_written old input done)

theorem write_runs (old : Ready c m src.heap epoch fb source z a w)
    (line : c.line i) (ptr : src.reg (Write.arg 0)=.ptr (c.registry.nodes.address (.line i)))
    (arg_ : Request) (input : Handles c source fb src arg_) (inj : Batch.Injective c)
    (bound : Bounded c (Write.result c epoch i arg_)) :
    ∃dst b time,Completed NavigationCompare.clock c src dst m b epoch (Write.result c epoch i arg_) i arg_ time ∧
      Ready (nextConfig c src i) b dst.heap (Write.result c epoch i arg_) fb source z a w := by
  obtain ⟨dst,b,time,done,_⟩ := Write.editor_runs src old.archive line ptr arg_ (args old input)
    (Write.registered_unique old.archive line inj) bound
  exact ⟨dst,b,time,done,old.write input done⟩

theorem Ready.discard (old : Ready c m h epoch fb source z a w)
    (reason : epoch.db.links.canonical.owner i=none ∨ ∀u,¬(Buckets.discard c epoch i).db.links.dirty u)
    (step : c.step h k m b (Buckets.discard c epoch i).db) :
    Ready c b k (Buckets.discard c epoch i) fb source z a w := by
  have mv : Motion c m h epoch fb source z a w c.extra b k (Buckets.discard c epoch i) := ⟨old,step,rfl⟩
  apply mv.ready (old.archive.discard reason step).1
  intro j present
  exact old.keys_ _ ((discard_facts old.archive.index reason).canonical _ present)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
