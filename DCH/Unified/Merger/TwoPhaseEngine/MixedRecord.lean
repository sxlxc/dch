module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedRemainder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base frame : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}
  {W : EdgeWindows S (discretize T H)} {item : Item S T H}

inductive Record (h : Heap) (τ : Params) (W : EdgeWindows S (discretize T H))
    (base frame : Heap) (s t : State) (prior : List Event) :
    Item S T H → List SiteData → List Event → ℕ → ℕ → ℕ → Prop
  | reverse {z} (rows : Region frame base z.ids)
      (pushed : Pushed s.heap t.heap (saved s (arg 3)) (saved t (arg 3)) z) :
      Record h τ W base frame s t prior (.previous z) [] [] 0 0 86
  | scan {j m ys fresh batch rs k rest phy} {entries : List (PhaseEvent S T H × Point)}
      (reports : Reports W [j] rs) (cols : Emissions τ prior (fresh ++ prior) rs)
      (count : fresh.length ≤ 2 * decisions rs)
      (clean : ∀ z ∈ ys, Clean t.heap z)
      (parked : ∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands rs ∧
        List.Forall₂ (Matches τ) bs ys)
      (pivots : (entries.map Prod.fst : Multiset _) = reportEvents rs) (len : entries.length = decisions rs)
      (starts : ∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1)
      (pay : Segment [j.z] ys (sliceUnits (entries.map measured).sum) (decisions rs) k)
      (part : Split t.heap (Emit.eventHeap fresh) rest)
      (rows : Region rest phy (batch ++ ys.flatMap SiteData.ids))
      (size : 2 * batch.length = 5 * fresh.length)
      (physical : ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy e.query.sep e.query.z ∧ DividerAt h frame e)
      (keys : Region frame base (added fresh batch ys)) :
      Record h τ W base frame s t prior (.stationary j m) ys fresh
        (sliceUnits (entries.map measured).sum) (decisions rs) (k+63)

variable {a b k : ℕ}

theorem Record.ledger (data : Record h τ W base frame s t prior item done fresh a b k)
    {xs ys : List SiteData} {c m w : ℕ} (rest : Ledger xs ⟨[],ys,c,m⟩ w) :
    Ledger (item.site::xs) ⟨[],ys ++ done,a+c,b+m⟩ (k+2+w) := by
  have le : 88 ≤ price := by
    unfold price unscaled
    rw [Nat.mul_add,Nat.mul_add _ 1 331]
    omega
  cases data with
  | reverse =>
    simp only [List.append_nil,Nat.zero_add]
    exact rest.reversed le
  | @scan j _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ _ pay =>
    have all := Ledger.stationary (overhead:=65) pay rest (by simp) (by omega)
    simpa only [Item.site,List.singleton_append,←Nat.add_assoc] using all

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
