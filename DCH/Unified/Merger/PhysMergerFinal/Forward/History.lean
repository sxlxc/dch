module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Dispatch
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Dispatch
import Mathlib.Tactic

/-! The marked mixed sweep has the same ledger and event bound. Its
additional rows are the selected pivot markers, included in its footprint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Decode
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}

open Mixed (Ledger)
/-- Each record is indexed by the physical stores on either side of a
mixed turn. Later scans prepend their tickets to the older log. -/
inductive History (x : Data) (d : Bool) (h : Heap) (τ : Params) (W : EdgeWindows S (discretize T H)) :
    Heap → State → List Event → List (Item S T H) → Heap → State →
      List SiteData → List Event → ℕ → ℕ → ℕ → Prop
  | stop {base : Heap} {s : State} {prior : List Event} : History x d h τ W base s prior [] base s [] [] 0 0 1
  | step {base frame last : Heap} {s t u : State} {prior : List Event} {item : Item S T H}
      {items : List (Item S T H)} {ys zs : List SiteData} {fresh later : List Event} {a b c m k w : ℕ}
      (one : Record x d h τ W base frame s t prior item ys fresh a b k)
      (more : History x d h τ W frame t (fresh ++ prior) items last u zs later c m w)
      (tail : ∀ i ∈ (sites items).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) :
      History x d h τ W base s prior (item::items) last u (zs ++ ys) (later ++ fresh)
        (a+c) (b+m) (k+2+w)

variable {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base frame : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}
  {W : EdgeWindows S (discretize T H)} {item : Item S T H}
  {a b k : ℕ}

theorem History.legacy (hist : History x d h τ W base s prior items frame t done fresh a b k) :
    Decode.History x d h τ W base s prior items frame t done fresh a b k := by
  induction hist with
  | stop => exact .stop
  | step one _ keep ih => exact .step one.legacy ih keep

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
