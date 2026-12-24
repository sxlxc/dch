module
public import DCH.Unified.Merger.TwoPhaseEngine.PlainPath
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


open ColumnRay Set DisjointCoreCreate.Bridge
namespace Wing

theorem unique_edge {U : Finset Point} {l r a c : Point} {x : ℝ}
    (one : Adjacent (upperVertices U) l r) (two : Adjacent (upperVertices U) a c)
    (lx : l.1 ≤ x) (rx : x < r.1) (ax : a.1 ≤ x) (cx : x < c.1) :
    l = a ∧ r = c := by
  have eq := upperVertex_x_injective one.1 two.1 (le_antisymm
    (le_of_not_gt fun gt => cx.not_ge ((two.2.2.2 _ one.1 gt).trans lx))
    (le_of_not_gt fun gt => rx.not_ge ((one.2.2.2 _ two.1 gt).trans ax)))
  subst a
  exact ⟨rfl,upperVertex_x_injective one.2.1 two.2.1 (le_antisymm
    (one.2.2.2 _ two.2.1 two.2.2.1) (two.2.2.2 _ one.2.1 one.2.2.1))⟩

def gate (scan : StageSource r I J K G b flip p xs f) (east : Bool) :=
  if east then scan.patch.east else scan.patch.west

theorem direct_bracket (a : Slab τ scan) {t : State} {h : Heap} {east : Bool}
    {v : ColumnRay.Window} {w : Loc} (live : Direct.Live scan.data h b)
    (empty : scan.data.cuts b = []) (clear : scan.x.family τ b = ∅)
    (sub : CertRefine.Seed.Contains h t.heap) (cur : At t w (gate scan east))
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ scan.data.lane b, Exact.XSign true (Exact.point w) τ z)
    (before : Before east ((gate scan east).eval τ) (w.eval τ).1)
    (range : (w.eval τ).1 ∈ Icc a.w.faces.p.point.1 a.w.faces.q.point.1)
    (pair : Consecutive (scan.data.lane b) v.l v.r) (br : Exact.Bracket τ v (w.eval τ)) :
    ∃ y, (wingBracketRoutine east).Runs t y (rate*20) t.size ∧ Keep t y ∧
      bankRegs y (if east then 13 else 12) = .ptr v.l.cache ∧
      bankRegs y (if east then 12 else 13) = .ptr v.r.cache := by
  have chain := (a.chains b).order
  have mem : gate scan east ∈ scan.data.lane b := by
    rw [scan.patch.cut];cases east <;> simp [gate]
  have bound : if east then (scan.hi.eval τ).1 ≤ ((gate scan east).eval τ).1
      else ((gate scan east).eval τ).1 ≤ (scan.lo.eval τ).1 := by
    cases east <;> simp [gate,Loc.eval,scan.patch.high,scan.patch.low]
  obtain ⟨loc,inv,lane,path⟩ := plain_path live empty chain w
  rw [←clear] at lane path
  have m : (gate scan east).eval τ ∈ ClippedChain ((painted τ J G).side b).toFinset
      (scan.x.family τ b) := by
    rw [clear,plain_chain,←mem_upperChain,←chain];exact List.mem_map_of_mem mem
  obtain ⟨y,run,_,keep,l,r,adj,hit,pl,pr⟩ := wingBracket_runs a (path east) sub
    (by rw [inv _ mem];exact cur) ready (fun z mz => signs _ (lane z mz)) m bound before range
  have el := (path east).eval _ adj.1
  have er := (path east).eval _ adj.2.1
  have left := hit.left
  have right := hit.right
  change ((loc l).eval τ).1 ≤ _ at left
  change _ < ((loc r).eval τ).1 at right
  rw [el] at left
  rw [er] at right
  rw [clear,plain_chain] at adj
  obtain ⟨rfl,rfl⟩ := unique_edge (pair.eval chain) adj br.left br.right left right
  rw [inv _ pair.mem.1] at pl
  rw [inv _ pair.mem.2] at pr
  exact ⟨_,run,keep,pl,pr⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
