module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedAdvance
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

variable {S T : Finset Point} {H : Finset Shortcut}

/-- Each record is indexed by the physical stores on either side of a
mixed turn. Later scans prepend their tickets to the older log. -/
inductive History (h : Heap) (τ : Params) (W : EdgeWindows S (discretize T H)) :
    Heap → State → List Event → List (Item S T H) → Heap → State →
      List SiteData → List Event → ℕ → ℕ → ℕ → Prop
  | stop {base s prior} : History h τ W base s prior [] base s [] [] 0 0 1
  | step {base frame last s t u prior item items ys zs fresh later a b c m k w}
      (one : Record h τ W base frame s t prior item ys fresh a b k)
      (more : History h τ W frame t (fresh ++ prior) items last u zs later c m w) :
      History h τ W base s prior (item::items) last u (zs ++ ys) (later ++ fresh)
        (a+c) (b+m) (k+2+w)

variable {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base frame : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}
  {W : EdgeWindows S (discretize T H)} {item : Item S T H}
  {a b k : ℕ}

theorem History.payment (hist : History h τ W base s prior items frame t done fresh a b k) :
    Ledger (sites items) ⟨[],done,a,b⟩ k ∧ fresh.length ≤ 2*b := by
  induction hist with
  | stop => exact ⟨Ledger.stop,le_rfl⟩
  | step one _ ih =>
    refine ⟨one.ledger ih.1,?_⟩
    have := ih.2
    rw [List.length_append]
    cases one with
    | reverse => simp;omega
    | scan => omega

theorem History.inventory (hist : History h τ W base s prior items frame t done fresh a b k) :
    ∃ ids, Region frame base (added fresh ids done) := by
  induction hist with
  | stop => exact ⟨[],by simp [added,dividers];exact ⟨by simp,by simp,by simp,fun _ _ lk => lk⟩⟩
  | @step _ _ _ _ _ _ _ _ _ ys zs fresh later _ _ _ _ _ _ one _ ih =>
    obtain ⟨ids,rows⟩ := ih
    cases one with
    | @reverse z grow _ =>
      refine ⟨ids ++ z.ids, (rows.compose grow).perm ?_⟩
      apply List.perm_iff_count.mpr
      intro i
      simp only [added,List.append_nil,List.count_append]
      omega
    | @scan _ _ _ _ batch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grow =>
      refine ⟨ids ++ batch, (rows.compose grow).perm ?_⟩
      apply List.perm_iff_count.mpr
      intro i
      simp only [added,dividers,List.map_append,List.flatMap_append,List.count_append]
      omega

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
