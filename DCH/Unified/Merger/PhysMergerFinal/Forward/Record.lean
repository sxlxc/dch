module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Single
public import DCH.Unified.Merger.PhysMergerFinal.Decode.History
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Single
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Previous
import Mathlib.Tactic

/-! Each dispatched site leaves a tape segment inside its exclusive rows.
Markers stay disjoint from tickets, dividers, and archived splitters. -/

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
open DisjointCoreBack
inductive Record (x : Data) (d : Bool) (h : Heap) (τ : Params) (W : EdgeWindows S (discretize T H))
    (base frame : Heap) (s t : State) (prior : List Event) :
    Item S T H → List SiteData → List Event → ℕ → ℕ → ℕ → Prop
  | reverse {z : SiteData} (rows : Region frame base z.ids)
      (pushed : Segment frame (saved s (arg 3)) (saved t (arg 3)) [.prior z] z.ids)
      (same : ∀ i ≠ z.addr, t.heap.lookup i = s.heap.lookup i)
      (stored : ∀ i ∈ z.ids, i ≠ z.addr → frame.lookup i = s.heap.lookup i) :
      Record x d h τ W base frame s t prior (.previous z) [] [] 0 0 72
  | scan {j : Job S T H} {m : ℕ} {ys : List SiteData} {fresh : List Event}
      {batch : List ℕ} {rs : List (Report S T H)} {k : ℕ} {rest phy : Heap} {os : List Op} {entries : List (PhaseEvent S T H × Point)}
      (reports : Reports W [j] rs) (cols : Emissions τ prior (fresh ++ prior) rs)
      (count : fresh.length ≤ 2 * decisions rs)
      (clean : ∀ z ∈ ys, Clean t.heap z)
      (parked : ∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands rs ∧
        List.Forall₂ (Refine.Matches τ) bs ys)
      (pivots : (entries.map Prod.fst : Multiset _) = reportEvents rs) (len : entries.length = decisions rs)
      (starts : ∀ p ∈ entries, Nearest p)
      (pay : Mixed.Segment [j.z] ys (sliceUnits (entries.map measured).sum) (decisions rs) k)
      (part : Split t.heap (Emit.eventHeap fresh) rest)
      (rows : Region rest phy (batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids))
      (size : 2 * batch.length = 5 * fresh.length)
      (physical : ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy e.query.sep e.query.z ∧ DividerAt h frame e)
      (keys : Region frame base (added fresh (batch ++ os.filterMap Op.spare) ys))
      (marks : Forest τ W [j] os rs) (turns : os.length = 2 * decisions rs + 1)
      (park : os.filterMap Op.parked = ys)
      (header : Segment frame (saved s (arg 3)) (saved t (arg 3)) (os.map Signal.turn)
        (batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids))
      (twins : TwinRows x (!d) frame os batch)
      (retained : ∀ z ∈ ys, Clean frame z) (carry : Carries x (!d) [j] ys) :
      Record x d h τ W base frame s t prior (.stationary j m) ys fresh
        (sliceUnits (entries.map measured).sum) (decisions rs) (k+63)


theorem Record.legacy {d : Bool} (data : Record x d h τ W base frame s t prior item done fresh a c k) :
    Decode.Record x d h τ W base frame s t prior item done fresh a c k := by
  cases data with
  | reverse rows pushed same stored => exact .reverse rows pushed same stored
  | scan reports cols count clean parked pivots len starts pay part rows size physical keys marks turns
      park header twins retained =>
    exact .scan reports cols count clean parked pivots len
      (fun _ m => ⟨(starts _ m).1,(starts _ m).2.1⟩) pay part rows size physical keys marks turns park header twins retained

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
