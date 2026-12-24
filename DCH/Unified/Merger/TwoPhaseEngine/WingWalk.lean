module
public import DCH.Unified.Merger.TwoPhaseEngine.WingProbe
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

def walk (east : Bool) : ℕ → Machine
  | 0 => .skip _ _
  | n+1 => .seq (port 27) (probe east) (branch east (walk east n))

def Found (east : Bool) (T : Finset Point) (H : Finset Shortcut) (τ : Params)
    (loc : Point → Loc) (w : Loc) (t : State) :=
  ∃ l r, Adjacent (ClippedChain T H) l r ∧
    Exact.Bracket τ ⟨[],loc l,loc r,[]⟩ (w.eval τ) ∧
    bankRegs t (if east then 13 else 12) = .ptr (loc l).cache ∧
    bankRegs t (if east then 12 else 13) = .ptr (loc r).cache

theorem found (path : Path east T H τ h loc) (arc : Arc east T H a b)
    (first : Before east a (w.eval τ).1) (stop : ¬ Before east b (w.eval τ).1)
    (cur : At s w (loc b)) (prev : bankRegs s 13 = .ptr (loc a).cache) :
    Found east T H τ loc w s := by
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

theorem walk_runs (path : Path east T H τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    (cur : At s w (loc a)) (m : a ∈ ClippedChain T H) (lt : Before east a (w.eval τ).1)
    (bound : Budget east T H a (w.eval τ).1 n) :
    ∃ t, (walk east n).Runs s t (rate*n) s.size ∧ Keep s t ∧ Found east T H τ loc w t := by
  induction n generalizing a s with
  | zero => exact (Nat.lt_irrefl 0 (bound.pos m lt)).elim
  | succ n ih =>
    obtain ⟨b,mb,arc⟩ := neighbor m lt dom
    obtain ⟨u,go,keep,next,prev,bit⟩ := probe_runs path sub cur ready arc mb (signs b mb)
    have tail : ∃ t, (if Before east b (w.eval τ).1 then walk east n else
        Routine.skip R_tp 10).Runs u t (rate*n) u.size ∧ Keep u t ∧ Found east T H τ loc w t := by
      split
      · exact ih (by rw [keep.1];exact sub) next mb (by assumption) (bound.step arc lt)
      exact ⟨u,(Routine.skip_runs _).mono (Nat.zero_le _) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,
        found path arc lt (by assumption) next prev⟩
    obtain ⟨t,run,kt,out⟩ := tail
    have call := Routine.seq_runs (port 27) go (branch_runs bit run)
    rw [walk]
    exact ⟨_,call.mono (by rw [Nat.mul_succ];unfold rate;omega) (max_le le_rfl go.output_size),
      ⟨kt.1.trans keep.1,fun j l r => (kt.2 j l r).trans (keep.2 j l r)⟩,out⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
