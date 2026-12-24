module
public import DCH.Unified.Merger.Splitter.ClosedMove
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Replay (Cursor Choice)
def highCode (oracle : Program) := seq (probeCode oracle 12 13)
  (dispatch (liftCode goCenter.code) (liftCode (goRight 12).code))

def roundCode (oracle : Program) := seq (probeCode oracle 10 11)
  (dispatch (liftCode goLeft.code) (branch 8 27 (liftCode (goRight 10).code) (highCode oracle)))

variable {s t : Mem} {xs : List Item} {p : ℕ} {a f : Rows}
  {c : ProtectedColoring xs.length} {oracle : Program} {cost l h : ℕ}

def second (c : ProtectedColoring n) (l h : ℕ) :=
  dispatchResult (.next (.grow (front l h+1) (back l h-1) (2*(l+1))))
    (.next (.narrow (back l h+1) h)) (probe c.inspect (back l h))

theorem high_runs (o : OpenTreeRep s xs p a f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c)
    (r : Ready s xs (.grow l h (l+1))) (hi : h ≤ xs.length) (lt : front l h < h) :
    Outcome (highCode oracle) s xs (.grow l h (l+1)) (2*cost+45) (second c l h) := by
  obtain ⟨u,go,k,seen⟩ := probe_runs o color r.2.2.1 r.2.2.2 (by decide) (by decide)
    (by unfold back;omega)
  have b := k.ready r
  have rep := k.rep o
  have next : Outcome (dispatch (liftCode goCenter.code) (liftCode (goRight 12).code))
      u xs (.grow l h (l+1)) (6+2) (second c l h) := by
    apply dispatch_runs rep.null rep.unit b seen
    · intro e
      rw [e] at seen
      exact center_runs rep b.2.1 b.1.modeEq b.2.2.1 seen.dir (by unfold back;omega)
        (by omega) _
    · intro e
      rw [e] at seen
      exact right_runs_move b.1 b.2.2.1 rep.unit seen (by decide)
  obtain ⟨t,run,q,out⟩ := next
  exact ⟨t,(go.seq run).mono (by omega) (by rw [k.fixed.size];simp),k.fixed.trans q,out⟩

theorem grow_step (v : Valid c l h) :
    Replay.step c.inspect (.grow l h (l+1)) =
      dispatchResult (.next (.narrow l (front l h-1))) (second c l h)
        (probe c.inspect (front l h)) := by
  have e : l+(l+1)-1 = l+l := by omega
  rw [Replay.step,e]
  generalize hj : min h (l+l) = j
  have same : front l h = j := hj
  rw [←same]
  cases g : probe c.inspect (front l h) with
  | found | suspend | left => rfl
  | right =>
    have chk := probe_spec v (j:=front l h) (by unfold front;have := v.ordered;omega) (min_le_left ..)
    rw [g] at chk
    have e' : back l h = max (front l h+1) (h+1-(l+1)) := by
      have := chk.1
      unfold back;omega
    simp only [dispatchResult,second,e']
    cases probe c.inspect (max (front l h+1) (h+1-(l+1))) <;> rfl

theorem round_runs (o : OpenTreeRep s xs p a f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c)
    (st : OracleArray.State c) (r : Ready s xs (Replay.atPos st)) :
    Outcome (roundCode oracle) s xs (Replay.atPos st) (4*cost+85)
      (Replay.step c.inspect (Replay.atPos st)) := by
  cases st with
  | narrow l h _ _ v =>
    have low := v.ordered
    have hi := v.bounded
    rw [Replay.atPos] at r ⊢
    obtain ⟨u,go,k,seen⟩ := probe_runs o color r.2.rank r.2.finger (by decide) (by decide)
      (by unfold mid;omega)
    have rep := k.rep o
    have b := k.ready r
    have eq : Replay.step c.inspect (.narrow l h) =
        dispatchResult (.next (.narrow l (mid l h-1))) (.next (.narrow (mid l h+1) h))
          (probe c.inspect (mid l h)) := by
      rw [Replay.step];unfold mid;cases probe c.inspect (l+(h-l)/2) <;> rfl
    rw [eq]
    have next := dispatch_runs (l:=liftCode goLeft.code)
      (r:=branch 8 27 (liftCode (goRight 10).code) (highCode oracle))
      (x:=.next (.narrow l (mid l h-1))) (y:=.next (.narrow (mid l h+1) h))
      (w:=2*cost+46) rep.null rep.unit b seen
    have run := next (by
      intro e
      have chk := probe_spec v (j:=mid l h) (by unfold mid;omega) (by unfold mid;omega)
      rw [e] at chk seen
      exact left_runs b.1 b.2 rep.unit seen.dir (by have := chk.1;omega) (by omega)) (by
      intro e
      rw [e] at seen
      obtain ⟨t,run,q,out⟩ := right_runs_move (cur:=.narrow l h) b.1 b.2.rank rep.unit seen
        (show 5 ≤ 2*cost+45 by omega)
      exact ⟨t,(Run.yes (b.1.modeEq.trans rep.null.symm) run).mono le_rfl (by simp),q,out⟩)
    obtain ⟨t,d,q,out⟩ := run
    exact ⟨t,(go.seq d).mono (by omega) (by rw [k.fixed.size];simp),k.fixed.trans q,out⟩
  | grow l h z _ v _ e _ =>
    subst z
    have low := v.ordered
    have hi := v.bounded
    rw [Replay.atPos,←e] at r ⊢
    rw [grow_step v]
    obtain ⟨u,go,k,seen⟩ := probe_runs o color r.2.1.rank r.2.1.finger (by decide) (by decide)
      (by unfold front;omega)
    have rep := k.rep o
    have b := k.ready r
    have chk := probe_spec v (j:=front l h) (by unfold front;omega) (min_le_left ..)
    have next := dispatch_runs (l:=liftCode goLeft.code)
      (r:=branch 8 27 (liftCode (goRight 10).code) (highCode oracle))
      (x:=.next (.narrow l (front l h-1))) (y:=second c l h)
      (w:=2*cost+46) rep.null rep.unit b seen
    have run := next (by
      intro e
      rw [e] at chk seen
      exact left_runs b.1 b.2.1 rep.unit seen.dir (by have := chk.1;omega) (by omega)) (by
      intro e
      rw [e] at chk
      obtain ⟨t,run,q,out⟩ := high_runs rep (by rw [k.reg 4 (by decide),k.reg 5 (by decide)];exact color)
        b hi chk.1
      exact ⟨t,(Run.no (i:=8) (j:=27) (by simp [b.1.modeEq,rep.null]) run).mono le_rfl (by simp),q,out⟩)
    obtain ⟨t,d,q,out⟩ := run
    exact ⟨t,(go.seq d).mono (by omega) (by rw [k.fixed.size];simp),k.fixed.trans q,out⟩

end DCH.Unified.Merger.Splitter.ClosedTree
