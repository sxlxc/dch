module

public import DCH.Incremental.Search
public import DCH.Kinetic.Primary
import Mathlib.Tactic

/-! Vertical search for Preparata's base structure. A record tests its
incoming edge against time. At equality, descend toward the line active
on the right of the breakpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger Kinetic Envelope RBTree Cslib.Algorithms.Lean
open Kinetic.Tournament

def expiry (N : Neighbors) : WithTop ℝ :=
  match N.prev with
  | none => ⊤
  | some l => ↑(edgeSlope l N.point)

private theorem timeOrder {S : Finset Point} {p q : Point} {s t : ℝ}
    (h : s ≤ t) (hp : p ∈ S) (hq : q ∈ S) (a : RightActive S p s) (b : RightActive S q t) :
    q.1 ≤ p.1 := by
  rcases h.eq_or_lt with rfl | h
  · exact (a.unique hp hq b) ▸ le_rfl
  exact active_antitone hp hq h ((active_iff_eq hp _).mp a.1) ((active_iff_eq hq _).mp b.1)

theorem expiry_test {S : Finset Point} {N : Neighbors} (valid : N.Valid S) {t}
    (a : RightAnswer S t) : ↑t < expiry N ↔ key N ≤ a.line.1 := by
  have vertex := a.rightActive.vertex a.stored
  cases e : N.prev with
  | none => simp [expiry,e, key, (show ∀ p ∈ upperVertices S, N.point.1 ≤ p.1 by simpa [e] using valid.prev_ok) _ vertex]
  | some l =>
    have adj : Adjacent (upperVertices S) l N.point := by simpa [e] using valid.prev_ok
    have mem := upperVertices_subset _ adj.2.1
    simp only [expiry,e,WithTop.coe_lt_coe,key]
    constructor
    · intro h
      exact active_antitone a.stored mem h ((active_iff_eq a.stored _).mp a.active)
        ((active_iff_eq mem _).mp (activity_edge adj).2)
    · intro bound
      by_contra! later
      exact (timeOrder later (upperVertices_subset _ adj.1) a.stored (rightActive_edge adj)
        a.rightActive).not_gt (adj.2.2.1.trans_le bound)

def seek (T : Tree) (t : ℝ) : TimeM ℕ (Option Record) :=
  let (best,n) := boundary true (fun N => decide (↑t < expiry N)) T
  ⟨best.map (fun N => (N.point,expiry N)),n+1⟩

theorem seek_correct {T S} (rep : Rep T S) (t : ℝ) : SeekOK S t (seek T t).ret ∧
    (seek T t).time ≤ 2*logBudget S.card+2 := by
  let test := fun N => decide (↑t < expiry N)
  have bound := boundary_cost true test T
  have cost : (seek T t).time ≤ 2*logBudget S.card+2 := by
    have := rep.depth_le
    have h := Nat.log_le_clog 2 (S.card+1)
    rw [← Nat.log2_eq_log_two] at h
    change (boundary true test T).2+1 ≤ 2*(1+Nat.clog 2 (S.card+1))+2
    omega
  refine ⟨?_,cost⟩
  rcases S.eq_empty_or_nonempty with rfl | hn
  · cases T with
    | nil => exact ⟨by simp [seek,boundary],by simp [seek,boundary]⟩
    | node c l k r =>
      have h := rep.valid k (RBTree.RBNode.mem_node.mpr (.inl rfl))
      simpa using upperVertices_subset _ h.vertex
  obtain ⟨a⟩ := rightAnswer_exists S hn t
  have hit (v) (hv : v ∈ T) : test v = true ↔ key v ≤ a.line.1 :=
    decide_eq_true_iff.trans (expiry_test (rep.valid v hv) a)
  have best := boundary_spec rep.wf.out.1 true test
    (fun v hv w hw h hw' => (hit v hv).mpr (h.le.trans ((hit w hw).mp hw')))
  obtain ⟨k,hk,eq⟩ := rep.complete a.line (a.rightActive.vertex a.stored)
  have hkey : key k = a.line.1 := congrArg Prod.fst eq
  obtain ⟨w,hw,hmax⟩ := best.2 k hk ((hit k hk).mpr hkey.le)
  obtain ⟨wm,pass⟩ := best.1 w hw
  have val := rep.valid w wm
  have same : w.point = a.line := upperVertex_x_injective val.vertex
    (a.rightActive.vertex a.stored) (le_antisymm ((hit w wm).mp pass) (hkey ▸ hmax))
  have expiryEq : expiry w = a.expires := by
    cases h : w.prev with
    | none =>
      exact (forever_of_first a (same ▸ (by simpa [h] using val.prev_ok : ∀ p ∈ upperVertices S, w.point.1 ≤ p.1))).symm
        |> fun eq => by simpa [expiry,h] using eq
    | some l =>
      simpa [expiry,h] using (expires_edge (by simpa [h] using val.prev_ok : Adjacent (upperVertices S) l w.point)
        a same.symm).symm
  have output : (seek T t).ret = some (record a) := by
    change ((boundary true test T).1.map _) = _
    rw [Option.mem_def.mp hw]
    simp [record,same,expiryEq]
  exact ⟨by simp [output,hn.ne_empty],fun v hv => ⟨a,Option.some.inj (output.symm.trans hv)⟩⟩

end DCH.Incremental
