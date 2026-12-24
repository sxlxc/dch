module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Ordered
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Single
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Previous
import Mathlib.Tactic

/-! Each dispatched site leaves a tape segment inside its exclusive rows.
Markers stay disjoint from tickets, dividers, and archived splitters. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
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
        List.Forall₂ (Matches τ) bs ys)
      (pivots : (entries.map Prod.fst : Multiset _) = reportEvents rs) (len : entries.length = decisions rs)
      (starts : ∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1)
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
      (retained : ∀ z ∈ ys, Clean frame z) :
      Record x d h τ W base frame s t prior (.stationary j m) ys fresh
        (sliceUnits (entries.map measured).sum) (decisions rs) (k+63)


theorem Record.ledger {d : Bool} (data : Record x d h τ W base frame s t prior item done fresh a c k)
    {xs ys : List SiteData} {c' m w : ℕ} (rest : Mixed.Ledger xs ⟨[],ys,c',m⟩ w) :
    Mixed.Ledger (item.site::xs) ⟨[],ys ++ done,a+c',c+m⟩ (k+2+w) := by
  have le : 88 ≤ Mixed.price := by
    unfold Mixed.price Mixed.unscaled
    rw [Nat.mul_add,Nat.mul_add _ 1 331]
    omega
  cases data with
  | reverse =>
    simp only [List.append_nil,Nat.zero_add]
    exact rest.reversed ((by decide : 74 ≤ 88).trans le)
  | @scan j _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ _ _ pay =>
    have all := Mixed.Ledger.stationary (overhead:=65) pay rest (by simp) (by omega)
    simpa only [Item.site,List.singleton_append,←Nat.add_assoc] using all



end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
