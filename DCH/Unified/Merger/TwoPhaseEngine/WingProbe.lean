module
public import DCH.Unified.Merger.TwoPhaseEngine.WingGeometry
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


open ColumnRay SymbolicApply FingerTree24Mut Set
namespace Wing
variable {s : State} {h : Heap} {east : Bool} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a b : Point} {x : ℝ} {n : ℕ}

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {loc : Point → Loc}

/-- A physical representation of the directed edges, independent of
the query column. The point-to-locator map is proof data only. -/
structure Path (east : Bool) (T : Finset Point) (H : Finset Shortcut)
    (τ : Params) (h : Heap) (loc : Point → Loc) : Prop where
  eval : ∀ a ∈ ClippedChain T H, (loc a).eval τ = a
  cache : ∀ a ∈ ClippedChain T H, TaggedPointRow h (loc a).cache (loc a).point
  edge : ∀ a b, Arc east T H a b → Hop h east (loc a) (loc b)

def probe (east : Bool) : Machine := .seq (port 27) ((hop east).toRoutine (port 27))
  (Zone.test false true 12)

def Keep (s t : State) := t.heap = s.heap ∧
  ∀ j : Fin 32, j ≠ 12 → j ≠ 13 → bankRegs t j = bankRegs s j

def branch (east : Bool) (more : Machine) : Machine :=
  ifEq (port 14) (high 15) (if east then .skip _ _ else more) (if east then more else .skip _ _)

def rate := Zone.cost false true + 13

theorem probe_runs (path : Path east T H τ h loc)
    (sub : CertRefine.Seed.Contains h s.heap) (cur : At s w (loc a))
    (ready : (Exact.point w).ready h) (arc : Arc east T H a b) (mb : b ∈ ClippedChain T H)
    (sign : Exact.XSign true (Exact.point w) τ (loc b)) :
    ∃ t, (probe east).Runs s t (11+Zone.cost false true) s.size ∧ Keep s t ∧
      At t w (loc b) ∧ bankRegs t 13 = .ptr (loc a).cache ∧
      (t.reg (port 14) = t.reg (high 15) ↔ (w.eval τ).1 < b.1) := by
  obtain ⟨u,go,hp,at_,prev,keep⟩ := hop_runs (path.edge a b arc) cur sub
  obtain ⟨t,test,k,bit⟩ := Zone.test_runs false true 12 at_.1 (path.cache b mb) at_.2.2
    ready (by rw [hp];exact sub)
  have eq : Zone.compare false true (Exact.point w) (loc b) = true ↔
      ((loc b).eval τ).1 ≤ (w.eval τ).1 := Zone.compare_iff rfl sign
  rw [path.eval _ mb] at eq
  have nil : t.reg (high 15) = .nil := (congrFun k.bank 15).trans at_.2.1
  have call := (Routine.seq_runs (port 27) go test).mono le_rfl (max_le le_rfl go.output_size)
  refine ⟨_,call,⟨k.heap.trans hp,fun j l r => (congrFun k.bank j).trans (keep j l r)⟩,
    ⟨(congrFun k.bank _).trans at_.1,nil,Exact.Query.keep at_.2.2 k.bank⟩,
    (congrFun k.bank _).trans prev,?_⟩
  rw [nil,←Fusion.reg_low,bit,←not_le,←eq]
  simp [Shadow.bit]

theorem branch_runs {t : State} {more : Machine} {k : ℕ}
    (bit : s.reg (port 14) = s.reg (high 15) ↔ x < b.1)
    (run : (if Before east b x then more else Routine.skip R_tp 10).Runs s t k s.size) :
    (branch east more).Runs s t (k+1) s.size := by
  unfold branch
  by_cases e : s.reg (port 14) = s.reg (high 15)
  · apply (ifEq_true e _).mono le_rfl (max_le le_rfl le_rfl)
    cases east <;> simpa [Before,bit.mp e,(bit.mp e).not_ge] using run
  apply (ifEq_false e _).mono le_rfl (max_le le_rfl le_rfl)
  have le := le_of_not_gt (mt bit.mpr e)
  cases east <;> simpa [Before,le,le.not_gt] using run

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
