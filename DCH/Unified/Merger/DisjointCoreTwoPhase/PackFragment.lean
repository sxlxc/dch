module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FirstReversal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Cleanup
open FingerTree24Mut (Step)
open scoped Classical

variable {s : State} {z : SiteData} {f h : Heap} {p : Word}

theorem packFragment (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (empty : saved s (cell 25) = .nil) (part : Split s.heap h f) (cuts : Cuts h z p .nil) :
    ∃ t, packAllRoutine.Runs s t 383 s.size ∧ t.heap = f ∧
      saved t (arg 3) = .nil ∧ ∀ i, i ≠ arg 3 → saved t i = saved s i := by
  have eq : s.put (slot (cell 25)) .nil = s := by
    rw [← empty,reg_saved];simp [Store.put]
  have first : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs
      s s 1 s.size := (Step.sound _ _ (show (Step.clear (slot (cell 25))).exec s = some s
        from congrArg some eq)).1
  obtain ⟨t,go,hp,sz,ptr,bank⟩ := discard_runs cur zero part cuts
  have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
    rw [← reg_saved,← reg_saved,cur,zero];simp
  have last : packLoop.Runs t t 1 t.size :=
    whileNeq_done (ptr.trans ((bank _ (by decide)).trans zero).symm)
  exact ⟨t,(Routine.seq_runs (port 27) first (whileNeq_step ne go last)).mono
    (by decide) (by omega),hp,ptr,bank⟩

theorem cut_ids (owner : z.owner = none) (i : ℕ) :
    i ∈ z.ids ↔ i ∈ cutHeap (Walk.fragment z) .nil .nil ∨ i ∈ z.storage := by
  cases a : z.lo.line <;> cases b : z.hi.line <;>
    simp [cutHeap,Walk.fragment,Archive.suspend,SiteData.install,SiteData.ids,
      descriptor,a,b,lineHeap,single,Finmap.notMem_empty,owner,Finmap.mem_keys] <;> tauto

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
