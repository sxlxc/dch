module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedPackLoop
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedFuse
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


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State} {j : BandJob} {block : HeldSegment S D tab}

open Cleanup
variable {H : Finset Shortcut} {rel : SiteBand S T H → SiteData → Prop}
    {bs : List (SiteBand S T H)} {zs : List SiteData}
theorem pack_all
    (stack : CoalescingStack (fun j b => Ready j f x side τ b) f rel s.heap (saved s (arg 3)) bs zs blocks)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t g u, packAllRoutine.Runs s t (386*bs.length+3) s.size ∧
      Hardware.Audited packAllRoutine s t (386*bs.length+3) s.size ∧
      Split t.heap u g ∧ Tape g x side τ u (saved t (cell 25)) blocks.reverse ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧
      saved t (arg 3) = .nil ∧ PackPreserved s t := by
  let u := s.put (slot (cell 25)) .nil
  have one : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have acc : Retained f .nil f (saved u (cell 31)) [] := by
    rw [keep _ (by decide),start];exact .nil
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : Tape (tab:=tab) (S:=S) (D:=D) f x side τ ∅ (saved u (cell 25)) [] := by
    rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨t,g,d,go,split,rows,out,stop,save⟩ := pack_loop stack part (keep _ (by decide))
    ((keep _ (by decide)).trans zero) tape acc
  rw [List.append_nil] at out rows
  have run : packAllRoutine.Runs s t (386*bs.length+3) s.size :=
    (Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl)
  refine ⟨t,g,d,run,Hardware.audited run,split,rows.mono out.rows.1,out,stop,?_⟩
  intro i hi a b
  exact (save i (fun e => (by decide : ¬10 ≤ (arg 3).val) (e ▸ hi)) b a
    (fun e => (by decide : ¬10 ≤ pendingEq.val) (e ▸ hi))).trans (keep i (fun e => a (Fin.ext e)))

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
