module
public import DCH.Unified.Merger.TwoPhaseEngine.WingTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open ColumnRay Set SpineCore
namespace Wing
variable {w : Loc} {east : Bool} {start : Point}

/-- While the old overlay is live, the two pointers found by the walk
already bracket the query on the edited clipped chain. No endpoint
slots are assumed in the normalized deck. -/
theorem overlay_runs (scan : StageSource r I J K G b flip p xs f) (w : Loc) :
    ∀ᶠ τ in levels, ∀ (a : Slab τ scan) (t : State) (base g h : Heap) (tab : IncidentTable)
      (east : Bool) (v : Loc),
      LiveGraph scan.x r base g tab → SpineOverlay scan.x g h → Chords scan.x b → (painted τ I K).Legal →
      CertRefine.Seed.Contains h t.heap → v ∈ scan.x.lane b → At t w v →
      (Exact.point w).ready h → v.eval τ ∈ ClippedChain ((painted τ I K).side b).toFinset (scan.x.family τ b) →
      (if east then (scan.hi.eval τ).1 ≤ (v.eval τ).1 else (v.eval τ).1 ≤ (scan.lo.eval τ).1) →
      Before east (v.eval τ) (w.eval τ).1 →
      (w.eval τ).1 ∈ Icc a.w.faces.p.point.1 a.w.faces.q.point.1 →
      ∃ y, (wingBracketRoutine east).Runs t y (rate*20) t.size ∧
        Hardware.Audited (wingBracketRoutine east) t y (rate*20) t.size ∧ Keep t y ∧
        ∃ l ∈ scan.x.lane b, ∃ r ∈ scan.x.lane b,
          Adjacent (ClippedChain ((painted τ J G).side b).toFinset (scan.x.family τ b)) (l.eval τ) (r.eval τ) ∧
          Exact.Bracket τ ⟨[],l,r,[]⟩ (w.eval τ) ∧
          bankRegs y (if east then 13 else 12) = .ptr l.cache ∧
          bankRegs y (if east then 12 else 13) = .ptr r.cache := by
  filter_upwards [overlay_signs scan.x b w] with τ signs
  intro a t base g h tab east v live ov chords legal sub mem cur ready m bound before range
  obtain ⟨loc,inv,lane,paths⟩ := overlay_path live ov (a.cert.directions b) legal chords v
  have pos : At t w (loc (v.eval τ)) := by rw [inv _ mem];exact cur
  have dom := span_before a.fr.shrink (a.fr.domain _ range).2
  obtain ⟨y,go,keep,result⟩ := walk_runs (paths east) ready (signs _ _ lane) dom sub pos m
    before (old_budget a bound range)
  have now := old_found a (paths east) m bound before result
  obtain ⟨l,r,adj,newEdge,exact_,pl,pr⟩ := now
  exact ⟨_,go,Hardware.audited go,keep,loc l,lane l adj.1,loc r,lane r adj.2.1,
    by rw [(paths east).eval _ adj.1,(paths east).eval _ adj.2.1];exact newEdge,
    exact_,pl,pr⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
