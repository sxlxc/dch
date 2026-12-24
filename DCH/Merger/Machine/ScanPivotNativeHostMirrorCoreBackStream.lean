module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHigh
import Mathlib.Tactic

/-! The station cycle is traversed once, starting after its permanent header. Field zero is available to hold the coincident source shell, and all existing client rows are framed. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Backlink
open HullScan
variable {base j : Storage} {stop root : ℕ} {zs ys : List HullScan.Row} {z : HullScan.Row} {c : Cell}
  {xs : List Cell} {s u t : Mem}

def first (zs : List HullScan.Row) := nextAt (zs.map Prod.fst) .nil
def source (xs : List Cell) := nextAt (xs.map Cell.addr) .nil

inductive Stream (h : Storage) (stop : ℕ) : List HullScan.Row → Prop
  | nil : Stream h stop []
  | cons {z : HullScan.Row} {zs : List HullScan.Row} (sample : Sample h z.1 z.2)
      (link : if z.1=stop then zs=[] else read h z.1 2=some (first zs))
      (tail : Stream h stop zs) : Stream h stop (z::zs)

structure Jobs (base h : Storage) (stop : ℕ) (zs : List HullScan.Row) : Prop where
  stream : Stream h stop zs
  sorted : zs.Pairwise (fun a b => a.2.1<b.2.1)
  unique : (zs.map Prod.fst).Nodup
  fresh : ∀z∈zs,z.1∉base.keys

structure Input (h : Storage) (xs : List Cell) : Prop where
  labels : ∀x∈xs,HasPayload h x
  links : SourceSplice.Links h 1 (xs.map Cell.addr) .nil
  sorted : xs.Pairwise (fun a b => a.point.1<b.point.1)

theorem Input.tail (a : Input h (c::xs)) : Input h xs :=
  ⟨fun _ m => a.labels _ (.tail _ m),a.links.2,(List.pairwise_cons.mp a.sorted).2⟩

theorem Jobs.tail (a : Jobs base h stop (z::zs)) : Jobs base h stop zs := by
  cases a.stream with
  | cons _ _ next =>
    exact ⟨next,(List.pairwise_cons.mp a.sorted).2,(List.nodup_cons.mp a.unique).2,fun _ m => a.fresh _ (.tail _ m)⟩

structure Frame (h k : Storage) (zs : List HullScan.Row) : Prop where
  keys : k.keys=h.keys
  off : ∀i,i∉zs.map Prod.fst → k.lookup i=h.lookup i
  other : ∀i (f : Fin 9),f≠0 → read k i f=read h i f

theorem Frame.refl (h : Storage) (zs : List HullScan.Row) : Frame h h zs :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Frame.cons (a : Frame h k zs) (z : HullScan.Row) : Frame h k (z::zs) :=
  ⟨a.keys,fun _ m => a.off _ (fun q => m (.tail _ q)),a.other⟩

theorem Frame.trans (a : Frame h j zs) (b : Frame j k zs) : Frame h k zs :=
  ⟨b.keys.trans a.keys,fun _ m => (b.off _ m).trans (a.off _ m),
   fun _ _ ne => (b.other _ _ ne).trans (a.other _ _ ne)⟩

theorem Frame.extends_ (a : Frame h k zs) (old : Merger.Physical.Extends base h)
    (free : ∀z∈zs,z.1∉base.keys) : Merger.Physical.Extends base k := by
  intro i row lookup
  apply Eq.trans (a.off i _) (old _ _ lookup)
  intro mem
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp mem
  exact free z m (Finmap.mem_of_lookup_eq_some lookup)

theorem Frame.stream (a : Frame h k zs) (path : Stream h stop ys) : Stream k stop ys := by
  induction path with
  | nil => exact .nil
  | cons sample link _ ih =>
    obtain ⟨v,at_,x,y,d⟩ := sample
    refine .cons ⟨v,at_,(a.other _ _ (by decide)).trans x,(a.other _ _ (by decide)).trans y,
      (a.other _ _ (by decide)).trans d⟩ ?_ ih
    split
    · simpa only [*,↓reduceIte] using link
    simpa only [*,↓reduceIte,a.other _ 2 (by decide)] using link

theorem Frame.pass (a : Frame h k zs) (jobs : Jobs base h stop ys) : Jobs base k stop ys :=
  ⟨a.stream jobs.stream,jobs.sorted,jobs.unique,jobs.fresh⟩

def Connected (h : Storage) (zs : List HullScan.Row) (xs : List Cell) :=
  ∀z∈zs,∀c∈xs,z.2=c.point → read h z.1 0=some (.ptr c.addr)

theorem payload (src : Input base (c::xs)) (old : Merger.Physical.Extends base h) :
    HasPayload h c := by
  obtain ⟨x,r,lk,p,q⟩ := src.labels _ List.mem_cons_self
  exact ⟨SourceSplice.Extends.read old x,r,old _ _ lk,p,q⟩

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
