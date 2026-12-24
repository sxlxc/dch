module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackFragment
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Phase Fusion Dispatch DisjointCoreBack
open scoped Classical

variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {side flip b : Bool} {pivot : Point} {L : List Point} {z : SiteData}

/-- A single exhausted inverted interval goes through both loops and
cleanup. Its entire footprint, including all splitter and descriptor rows,
is absent on return, with an audited release for each deleted address. -/
theorem twoPhaseCoreRoutine_runs_reversal
    (input : TwoPhaseInput s d J G old [z] I K side pivot L flip extra)
    (tag : action z = .walk b) (miss : Walk.target s z b = .nil) :
    ∃ t, (twoPhaseCoreRoutine side).Runs s t (siteReserve z + 640) s.size ∧
      Hardware.Audited (twoPhaseCoreRoutine side) s t (siteReserve z + 640) s.size ∧
      (∀ i ∈ z.ids, i ∉ t.heap) ∧ (∀ i ∉ z.ids, t.heap.lookup i = s.heap.lookup i) ∧
      ∃ f, Split t.heap d.directory f ∧ Nonempty (QueueInput (queueMem t) [] f f) := by
  obtain ⟨a,k,frame,one,seen,bill,head,ptr,events,cuts,part,off,read⟩ :=
    input.first_reversal tag miss
  have zero := seen.zero input.zero
  have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by
    rw [input.head,← reg_saved,input.zero];exact Word.noConfusion
  have stop : a.reg (port 0) = .nil := head
  have done_ : phaseOneRoutine.Runs a a 1 a.size := whileNeq_done (stop.trans zero.symm)
  have first := whileNeq_step ne one done_
  have blank := (seen.fixed (cell 25) (by decide) (by decide)).trans input.jobs_nil
  obtain ⟨u,pack,out,_,save⟩ := packFragment ptr zero blank part cuts
  have empty := (save (cell 25) (by decide)).trans blank
  obtain ⟨v,init,hp,pos,list,_,key,keep⟩ := Fusion.init_runs u
  have halt : (Fusion.loop side).Runs v v 1 v.size := whileNeq_done ((pos.trans empty).trans key.symm)
  have join : (fuseAllRoutine side).Runs u v 9 u.size :=
    (Routine.seq_runs (port 27) init halt).mono le_rfl (max_le le_rfl init.output_size)
  let w := candidates side v
  have start : w.reg (port 0) = .nil := by
    simp only [w,candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),
      Function.update_self,list]
  have nil : saved w (arg 9) = .nil := by
    simp (disch := first | exact apart _ _ | apply slots_ne; decide) only
      [w,reg_saved,candidates,Store.put,Function.update_of_ne]
    exact key
  have loop : drain.Runs w w 1 w.size := whileNeq_done (start.trans nil.symm)
  have second : (phaseTwoRoutine side).Runs v w 17 v.size :=
    (Routine.seq_runs (port 27) (loadCandidates_runs side v) loop).mono le_rfl (max_le le_rfl le_rfl)
  have fixed : Preserved u w := keep.trans (preserved_candidates side v)
  have bank (i) (hi : Protected i) (d : i ≠ arg 3) := (fixed i hi).trans (save i d)
  have protected_ (i) (hi : Protected i) (d : i ≠ arg 3) (e : i ≠ Emit.source 3) :=
    (bank i hi d).trans (seen.fixed i hi.1 e)
  have exit_ : ExitBank s w := by
    have aux (i) (hi : Protected i) := protected_ i hi
    exact ⟨(aux _ (by unfold Protected;decide) (by decide) (by decide)).trans input.retired_nil,
      aux _ (by unfold Protected;decide) (by decide) (by decide),
      aux _ (by unfold Protected;decide) (by decide) (by decide)⟩
  obtain ⟨t,last,heap,h,n,dir⟩ := Cleanup.finish_nil exit_.reclaimed
    ((bank _ (by unfold Protected;decide) (by decide)).trans events)
  have go := Routine.seq_runs (port 27) first (Routine.seq_runs (port 27)
    (Routine.seq_runs (port 27) pack join) (Routine.seq_runs (port 27) second last))
  have run : (twoPhaseCoreRoutine side).Runs s t (siteReserve z + 640) s.size :=
    go.mono (by rw [show Cleanup.cost 0 0 = 80 from rfl];omega)
      (by have := one.output_size;have := pack.output_size;have := join.output_size
          have := second.output_size;omega)
  have final : t.heap = frame := heap.trans (hp.trans out)
  have ids := cut_ids (input.sites z List.mem_cons_self).plain
  have same (i) (m : i ∉ z.ids) : t.heap.lookup i = s.heap.lookup i := by
    rw [final,← read i m,part.eq,Finmap.lookup_union_right (fun hit => m ((ids i).mpr (.inl hit)))]
  refine ⟨t,run,Hardware.audited run,?_,same,terminal_queue_ready input.toOpenedFrame
    (by simpa using same) h n (dir.trans exit_.directory)⟩
  intro i m
  rw [final]
  rcases (ids i).mp m with inD|inS
  · exact part.sep _ inD
  intro hit
  apply off i inS
  rw [part.eq,Finmap.mem_union]
  exact .inr hit

end DCH.Unified.Merger.DisjointCoreTwoPhase
