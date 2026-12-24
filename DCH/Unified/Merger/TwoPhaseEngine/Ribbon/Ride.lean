module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Physical
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalk
import Mathlib.Tactic

/-! Sweep a moving column through the representative path using a reusable comparison loop. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay SymbolicApply Set
open Wing DCH.Unified.JoinDelete
variable {s : State} {h : Heap} {east : Bool} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a b : Point} {x : ℝ} {n : ℕ}

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {loc : Point → Loc}

/-- A physical representation of the directed edges, independent of
the query column. The point-to-locator map is proof data only. -/
structure Road (east : Bool) (T : Finset Point) (H : Finset Shortcut)
    (τ : Params) (h : Heap) (loc : Point → Loc) : Prop where
  eval : ∀ a ∈ ClippedChain T H, (loc a).eval τ = a
  cache : ∀ a ∈ ClippedChain T H, TaggedPointRow h (loc a).cache (loc a).point
  edge : ∀ a b, Arc east T H a b → Climb h east (loc a) (loc b)

def sampleArc (east : Bool) : Machine := .seq (port 27) ((climb east).toRoutine (port 27))
  (Zone.test false true 12)

def unitCost := Zone.cost false true + 22

theorem sampleArc_runs (path : Road east T H τ h loc)
    (sub : CertRefine.Seed.Contains h s.heap) (cur : At s w (loc a))
    (ready : (Exact.point w).ready h) (arc : Arc east T H a b) (mb : b ∈ ClippedChain T H)
    (sign : Exact.XSign true (Exact.point w) τ (loc b)) :
    ∃ t, (sampleArc east).Runs s t (20+Zone.cost false true) s.size ∧ Keep s t ∧
      At t w (loc b) ∧ bankRegs t 13 = .ptr (loc a).cache ∧
      (t.reg (port 14) = t.reg (high 15) ↔ (w.eval τ).1 < b.1) := by
  obtain ⟨u,go,hp,at_,prev,keep⟩ := climb_runs (path.edge a b arc) cur sub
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

theorem located (path : Road east T H τ h loc) (arc : Arc east T H a b)
    (first : Before east a (w.eval τ).1) (stop : ¬ Before east b (w.eval τ).1)
    (cur : At s w (loc b)) (prev : bankRegs s 13 = .ptr (loc a).cache) :
    Wing.Found east T H τ loc w s := by
  refine ⟨_,_,arc,⟨?_,?_,?_⟩,?_,?_⟩
  · have lt := arc.2.2.1
    simpa [ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right,
      path.eval _ arc.1,path.eval _ arc.2.1] using lt
  · rw [path.eval _ arc.1]
    cases east
    · exact le_of_not_gt stop
    exact first
  · rw [path.eval _ arc.2.1]
    cases east
    · exact first
    exact lt_of_not_ge stop
  · cases east
    · exact cur.1
    exact prev
  cases east
  · exact prev
  exact cur.1

/-- The eastward walk stops on the first strict successor of the pivot.
The proof counts its visits. The machine never loads a length. -/
def along : Machine := repeatWhileNeq (port 14) (high 15) (port 27) (sampleArc true)

def ride : Machine := .seq (port 27) (sampleArc true) along

theorem ride_runs (path : Road true T H τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    (cur : At s w (loc a)) (m : a ∈ ClippedChain T H) (lt : Before true a (w.eval τ).1)
    (bound : Budget true T H a (w.eval τ).1 n) :
    ∃ t, ride.Runs s t (unitCost*n) s.size ∧ Keep s t ∧ Wing.Found true T H τ loc w t ∧
      (s.reg (port 14) ≠ s.reg (high 15) → along.Runs s t (unitCost*n+1) s.size) := by
  induction n generalizing a s with
  | zero => exact (Nat.lt_irrefl 0 (bound.pos m lt)).elim
  | succ n ih =>
    obtain ⟨b,mb,arc⟩ := neighbor m lt dom
    obtain ⟨u,go,keep,next,prev,bit⟩ := sampleArc_runs path sub cur ready arc mb (signs b mb)
    have tail : ∃ t, along.Runs u t (unitCost*n+1) u.size ∧ Keep u t ∧ Wing.Found true T H τ loc w t := by
      by_cases le : (b.1 ≤ (w.eval τ).1)
      · obtain ⟨t,_,kept,out,loop⟩ := ih (by rw [keep.1];exact sub) next mb le (bound.step arc lt)
        exact ⟨t,loop (mt bit.mp le.not_gt),kept,out⟩
      have done : along.Runs u u 1 u.size := whileNeq_done (bit.mpr (lt_of_not_ge le))
      exact ⟨u,done.mono (by omega) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,
        located path arc lt le next prev⟩
    obtain ⟨t,run,kt,out⟩ := tail
    have fee : 20 + Zone.cost false true + 2 + unitCost*n = unitCost*(n+1) := by
      rw [Nat.mul_succ]; unfold unitCost; omega
    refine ⟨t,(Routine.seq_runs (port 27) go run).mono (by omega) (max_le le_rfl go.output_size),
      ⟨kt.1.trans keep.1,fun j l r => (kt.2 j l r).trans (keep.2 j l r)⟩,out,fun ne => ?_⟩
    exact (whileNeq_step ne go run).mono (by omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))

variable {G : Finset Shortcut} {v : ColumnRay.Window}

theorem located_caches {t : State} (path : Road east T G τ h loc)
    (out : Wing.Found east T G τ loc w t)
    (adj : Adjacent (ClippedChain T G) (v.l.eval τ) (v.r.eval τ))
    (lv : loc (v.l.eval τ) = v.l) (rv : loc (v.r.eval τ) = v.r)
    (br : Exact.Bracket τ v (w.eval τ)) :
    bankRegs t (if east then 13 else 12) = .ptr v.l.cache ∧
    bankRegs t (if east then 12 else 13) = .ptr v.r.cache := by
  obtain ⟨l,r,edge,hit,pl,pr⟩ := out
  have left : ((loc l).eval τ).1 ≤ _ := hit.left
  have right : _ < ((loc r).eval τ).1 := hit.right
  rw [path.eval _ edge.1] at left
  rw [path.eval _ edge.2.1] at right
  have eq : ClippedChain T G = upperVertices (discretize T G) := by
    rw [ClippedChain,upperVertices,discretize_exact]
  rw [eq] at adj edge
  obtain ⟨rfl,rfl⟩ := unique_edge adj edge br.left br.right left right
  rw [lv] at pl
  rw [rv] at pr
  exact ⟨pl,pr⟩


end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
