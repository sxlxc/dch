module
public import DCH.Unified.Merger.TwoPhaseEngine.RawProbe
public import DCH.Unified.Merger.TwoPhaseEngine.PivotTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreTwoPhase ColumnRay PerturbCmp Overlay SymbolicApply
open TieBookWrapper (Heap)
open scoped Classical

variable {s : State} {h : Heap} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a : Point} {n : ℕ} {loc : Point → Loc}

/-- The eastward walk stops on the first strict successor of the pivot.
The proof counts its visits. The machine never loads a length. -/
def rawEast : Machine := repeatWhileNeq (port 14) (high 15) (port 27) (rawProbe true)

def rawFromWest : Machine := .seq (port 27) (rawProbe true) rawEast

theorem rawFromWest_runs (path : RawPath true T τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T ∅, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    (cur : At s w (loc a)) (m : a ∈ ClippedChain T ∅) (lt : Before true a (w.eval τ).1)
    (bound : Budget true T ∅ a (w.eval τ).1 n) :
    ∃ t, rawFromWest.Runs s t (rate*n) s.size ∧ Keep s t ∧ Found true T ∅ τ loc w t ∧
      (s.reg (port 14) ≠ s.reg (high 15) → rawEast.Runs s t (rate*n+1) s.size) := by
  induction n generalizing a s with
  | zero => exact (Nat.lt_irrefl 0 (bound.pos m lt)).elim
  | succ n ih =>
    obtain ⟨b,mb,arc⟩ := neighbor m lt dom
    obtain ⟨u,go,keep,next,prev,bit⟩ := rawProbe_runs path sub cur ready arc mb (signs b mb)
    have tail : ∃ t, rawEast.Runs u t (rate*n+1) u.size ∧ Keep u t ∧ Found true T ∅ τ loc w t := by
      by_cases le : (b.1 ≤ (w.eval τ).1)
      · obtain ⟨t,_,kept,out,loop⟩ := ih (by rw [keep.1];exact sub) next mb le (bound.step arc lt)
        exact ⟨t,loop (mt bit.mp le.not_gt),kept,out⟩
      have done : rawEast.Runs u u 1 u.size := whileNeq_done (bit.mpr (lt_of_not_ge le))
      exact ⟨u,done.mono (by omega) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,
        rawFound path arc lt le next prev⟩
    obtain ⟨t,run,kt,out⟩ := tail
    have fee : 11 + Zone.cost false true + 2 + rate*n = rate*(n+1) := by
      rw [Nat.mul_succ]; unfold rate; omega
    refine ⟨t,(Routine.seq_runs (port 27) go run).mono (by omega) (max_le le_rfl go.output_size),
      ⟨kt.1.trans keep.1,fun j l r => (kt.2 j l r).trans (keep.2 j l r)⟩,out,fun ne => ?_⟩
    exact (whileNeq_step ne go run).mono (by omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))


variable {east : Bool} {v : ColumnRay.Window}
theorem raw_caches {t : State} (path : RawPath east T τ h loc)
    (out : Found east T ∅ τ loc w t)
    (adj : Adjacent (ClippedChain T ∅) (v.l.eval τ) (v.r.eval τ))
    (lv : loc (v.l.eval τ) = v.l) (rv : loc (v.r.eval τ) = v.r)
    (br : Exact.Bracket τ v (w.eval τ)) :
    bankRegs t (if east then 13 else 12) = .ptr v.l.cache ∧
    bankRegs t (if east then 12 else 13) = .ptr v.r.cache := by
  obtain ⟨l,r,edge,hit,pl,pr⟩ := out
  have left : ((loc l).eval τ).1 ≤ _ := hit.left
  have right : _ < ((loc r).eval τ).1 := hit.right
  rw [path.eval _ edge.1] at left
  rw [path.eval _ edge.2.1] at right
  have eq : ClippedChain T ∅ = upperVertices (discretize T ∅) := by
    rw [ClippedChain,upperVertices,discretize_exact]
  rw [eq] at adj edge
  obtain ⟨rfl,rfl⟩ := unique_edge adj edge br.left br.right left right
  rw [lv] at pl
  rw [rv] at pr
  exact ⟨pl,pr⟩

theorem Found.raw_test (found : Found true T ∅ τ loc w s) (path : RawPath true T τ h loc)
    (pw : bankRegs s 8 = .ptr w.cache) (cw : TaggedPointRow h w.cache w.point)
    (sub : CertRefine.Seed.Contains h s.heap)
    (sign : ∀ a b, Adjacent (ClippedChain T ∅) a b →
      Exact.SideSign true (Exact.point w) τ (loc a) (loc b)) :
    ∃ t, aboveAt.Runs s t (6+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      bankRegs t = bankRegs s ∧
      (low t).reg 14 = Shadow.bit (decide (height T ∅ (w.eval τ) ≤ (w.eval τ).2)) := by
  obtain ⟨a,b,edge,⟨_,lo,hi⟩,pa,pb⟩ := found
  obtain ⟨t,run,hp,keep,out⟩ := aboveAt_runs (a:=loc a) (b:=loc b) (w:=w) pa pb pw
    (path.cache a edge.1) (path.cache b edge.2.1) cw sub
  have l := path.eval a edge.1
  have r := path.eval b edge.2.1
  have spec := aboveBit_spec (a:=loc a) (b:=loc b) (w:=w) (τ:=τ)
    (by rw [l,r];exact edge.2.2.1) (sign a b edge)
  rw [l,r] at spec
  rw [l] at lo
  rw [r] at hi
  have adj : Adjacent (upperVertices (discretize T ∅)) a b := by
    simpa only [ClippedChain,upperVertices,discretize_exact] using edge
  rw [←edge_roof adj ⟨lo,hi.le⟩] at spec
  exact ⟨t,run,hp,keep,out.trans (congrArg Shadow.bit (Bool.eq_iff_iff.mpr
    (spec.trans decide_eq_true_iff.symm)))⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
