module

public import DCH.Parametric.ResidentDispatch
import Mathlib.Tactic

/-! Any finite redistribution list executes in order on the shared heap.
Time telescopes resident credits. Peak space is bounded by the largest
intermediate population plus the fixed caller's frame. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.ResidentCommands
open PointerMachine HeapFrame Merger.Physical.BridgeCode ResidentFleet
open scoped Classical

structure Output (h : Rows 6) (t : Mem) (D : Finset ℕ) (m b : ℕ→Slot) (cs : List Command) (k : ℕ) : Prop where
  fleet : Rep t.heap D b
  value : summary b=result (summary m) cs
  headers : ∀i,(b i).header=(m i).header
  extents : sidecars h t.heap D m
  frame : ResidentFleet.Frame h t.heap (region D m) (region D b)
  charge : k+assets D b≤assets D m+work (summary m) cs

theorem loop_runs (s : Mem) (cs : List Command) {D m} (fleet : Rep s.heap D m)
    (ready : Ready s cs) (list : ListAt s.heap cs) (apart : External (region D m) cs)
    (valid : Valid D (summary m) cs) :
    ∃ t b k,loop.Runs s t k ((s.heap.keys\region D m).card+peak D (summary m) cs) ∧ Output s.heap t D m b cs k := by
  induction cs generalizing s m with
  | nil =>
    have no : test.target s=some false := by simp [test,Comparison.target,ready.2.2,ready.2.1,marker,front]
    exact ⟨s,m,1,(Routine.while_done no).mono le_rfl (fleet_space fleet),
      ⟨fleet,rfl,fun _ => rfl,fun _ _ => rfl,⟨rfl,fun _ _ _ => rfl⟩,by simp [work,Nat.add_comm]⟩⟩
  | cons c cs ih =>
    have yes : test.target s=some true := by simp [test,Comparison.target,ready.2.2,ready.2.1,marker,front]
    obtain ⟨t,b,k,first⟩ := body_runs fleet ready list valid.1 valid.2.1
    obtain ⟨tail,free⟩ := ListAt.move list.2 (fun i hi => apart i (.tail _ hi)) first.frame
    obtain ⟨u,z,j,run,done_⟩ := ih t first.fleet first.next tail free (first.value ▸ valid.2.2)
    have all_ := Routine.while_step yes first.run run
    have ss : s.size≤(s.heap.keys\region D m).card+capacity D (summary m) := fleet_space fleet
    have ts := first.run.output_size
    have rest := done_.charge
    rw [first.value] at rest
    refine ⟨u,z,k+2+j,all_.mono le_rfl ?_,⟨done_.fleet,done_.value.trans (congrArg (fun a => result a cs) first.value),
      fun i => (done_.headers i).trans (first.headers i),?_,first.frame.trans done_.frame,?_⟩⟩
    · rw [first.frame.keys,first.value]
      change max (max s.size (s.size+7+6*(m c.resident).image.points.card))
          (max t.size (_+peak D (advance (summary m) c) cs))≤
        _+max (capacity D (summary m)+7+6*(m c.resident).image.points.card) _
      omega
    · intro i hi
      have both := done_.extents i hi
      rw [first.headers] at both
      exact both.trans (first.extents i hi)
    · have paid := first.charge
      change _≤assets D m+(SecondaryHeader.epochPrice c.erase (m c.resident).image.points.card+48+_)
      omega

/-- Register 39 holds the command list's first pointer or nil. The program
initializes its scratch registers and leaves all input command records available. -/
theorem program_runs (s : Mem) (cs : List Command) {D m} (fleet : Rep s.heap D m)
    (ptr : s.reg 39=front cs) (list : ListAt s.heap cs) (apart : External (region D m) cs)
    (valid : Valid D (summary m) cs) :
    ∃ t b k,program.Runs s t (5+k) ((s.heap.keys\region D m).card+peak D (summary m) cs) ∧
      Output s.heap t D m b cs k ∧ ListAt t.heap cs ∧ External (region D b) cs := by
  let z := s.put 42 .nil
  have ev : init.exec s=some (marked z) := by
    change (assign (.clear 42)).exec s >>= mark.exec = _
    exact (show (assign (.clear 42)).exec s=some z from rfl) ▸ mark_exec z rfl
  have ready : Ready (marked z) cs := ⟨ptr,rfl,congrArg marker ptr⟩
  obtain ⟨t,b,k,run,out⟩ := loop_runs (marked z) cs fleet ready list apart valid
  have full := Routine.seq_runs 42 (init.sound 42 ev).1 run
  have cap := run.input_size
  obtain ⟨same,free⟩ := list.move apart out.frame
  exact ⟨t,b,k,full.mono (by change 4+1+k≤5+k;omega) (max_le cap le_rfl),out,same,free⟩

end DCH.Parametric.ResidentCommands
