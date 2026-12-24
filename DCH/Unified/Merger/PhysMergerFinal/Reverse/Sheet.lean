module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Pin
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Arrangement
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CutRows
import Mathlib.Tactic

/-! Physical bands in right-to-left order. Each entry owns its header
and all descriptor, line and splitter rows used by that band. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode
open SplitterFast (fastSplitter)

structure Body (h : Heap) (z : SiteData) : Prop where
  low : EndRows h z.lo
  high : EndRows h z.hi
  sub : Seed.Contains z.storage h
  suspended : z.closed = true ∧ ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

structure Empty (h : Heap) (z : SiteData) : Prop where
  owner : z.owner = none
  storage : z.storage = ∅
  low : EndRows h z.lo
  high : EndRows h z.hi

inductive Entry
  | normal (z : SiteData) (p : Word)
  | whole (j : BandJob)
  | cuts (z : SiteData)
  | left (j : BandJob) (cut : BoundRec)
  | right (i : ℕ) (cut hi : BoundRec)

def Entry.addr : Entry → ℕ
  | .normal z _ | .cuts z => z.addr
  | .whole j | .left j _ => j.addr
  | .right i _ _ => i

def Entry.row : Entry → Word → TieBookWrapper.Row
  | .normal z p, w => siteRow z p w
  | .whole j, w => j.raw w
  | .cuts z, w => siteRow z .nil w (.ptr z.addr)
  | .left j cut, w => j.leftHalf cut w
  | .right i cut hi, w => rightHalf i cut hi w

def Entry.ids : Entry → List ℕ
  | .normal z _ | .cuts z => z.ids
  | .whole j => j.addr :: (boundaryIds j.lo ++ boundaryIds j.hi)
  | .left j cut => j.addr :: (boundaryIds j.lo ++ boundaryIds cut)
  | .right i cut hi => i :: (boundaryIds cut ++ boundaryIds hi)

def Entry.live (x : Data) (sd : Bool) (h : Heap) : Entry → Prop
  | .normal z _ => Body h z
  | .whole j => Anchor x sd h false j.lo ∧ Anchor x sd h true j.hi
  | .cuts z => Empty h z
  | .left j cut => Anchor x sd h false j.lo ∧ EndRows h cut
  | .right _ cut hi => EndRows h cut ∧ Anchor x sd h true hi

def Entry.ofSignal : Signal → Option Entry
  | .prior z => some (.cuts z)
  | .turn (.pause z p) => some (.normal z p)
  | .turn (.invert j) => some (.whole j)
  | .turn (.select _) => none

def cur (es : List Entry) := front (es.map Entry.addr)

def Links (h : Heap) : List Entry → Prop
  | [] => True
  | e :: es => h.lookup e.addr = some (e.row (cur es)) ∧ Links h es

structure Sheet (x : Data) (sd : Bool) (base h : Heap) (es : List Entry) : Prop where
  rows : Region h base (es.flatMap Entry.ids)
  links : Links h es
  live : ∀ e ∈ es, Entry.live x sd h e

variable {S T : Finset Point} {H : Finset Shortcut}

inductive Fits (τ : Params) : SiteBand S T H → Entry → Prop
  | normal {a b z p} (ok : Second.Plain τ (.ordinary (.normal a b) : SiteBand S T H) z) :
      Fits τ (.ordinary (.normal a b)) (.normal z p)
  | whole {e f j} (lo : Faces τ false j.lo e) (hi : Faces τ true j.hi f) :
      Fits τ (.reversed (.equality e) (.equality f)) (.whole j)
  | cuts {a b z} : Fits τ (.reversed (.cut a) (.cut b)) (.cuts z)
  | left {e b j cut} (lo : Faces τ false j.lo e) :
      Fits τ (.reversed (.equality e) (.cut b)) (.left j cut)
  | right {a f i cut hi} (high : Faces τ true hi f) :
      Fits τ (.reversed (.cut a) (.equality f)) (.right i cut hi)

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
