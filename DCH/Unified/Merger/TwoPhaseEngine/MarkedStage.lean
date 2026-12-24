module
public import DCH.Unified.Merger.TwoPhaseEngine.MarkedLoop
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedFuse
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateBank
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


namespace Second.Direction
open ColumnRay MergerBands Fusion Pinned CertRefine DCH.Unified.JoinDelete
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
    ∃ t g u, routine.Runs s t (394*bs.length+3) s.size ∧
      Hardware.Audited routine s t (394*bs.length+3) s.size ∧
      Split t.heap u g ∧ Tape g x side τ u (saved t (cell 25)) blocks.reverse ∧
      Retained f .nil g (saved t (cell 31)) zs.reverse ∧
      saved t (arg 3) = .nil ∧ Keeps s t ∧ bit t = first (ArchiveWindow.interiorBands bs.reverse) (bit s) := by
  let u := s.put (slot (cell 25)) .nil
  have one : (rClear (slot (cell 25))).Runs s u 1 s.size :=
    rClear_runs _ _
  have keep (k : Fin R_core) (d : k.val ≠ (cell 25).val) : saved u k = saved s k :=
    Function.update_of_ne (slots_ne d) ..
  have acc : Retained f .nil f (saved u (cell 31)) [] := by
    rw [keep _ (by decide),start];exact .nil
  have part : Split u.heap s.heap ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  have tape : Tape (tab:=tab) (S:=S) (D:=D) f x side τ ∅ (saved u (cell 25)) [] := by
    rw [reg_saved];simp [u,Store.put];exact .nil
  obtain ⟨t,g,d,go,split,rows,out,stop,fixed,save⟩ := marked_loop stack part (keep _ (by decide))
    ((keep _ (by decide)).trans zero) tape acc
  rw [List.append_nil] at out rows
  have run : routine.Runs s t (394*bs.length+3) s.size :=
    (Routine.seq_runs (port 27) one go).mono (by omega) (max_le le_rfl le_rfl)
  refine ⟨t,g,d,run,Hardware.audited run,split,rows.mono out.rows.1,out,stop,?_,?_⟩
  · refine Keeps.trans (t:=u) ?_ fixed
    rintro i (rfl|rfl|rfl) <;> exact keep _ (by decide)
  have change : bit u = bit s := by rw [bit,bit,keep _ (by decide)]
  rw [save,change,bitOf]
  have shape := congrArg Prod.snd (scanBands_spec bs.reverse)
  rw [List.reverse_reverse] at shape
  exact congrArg (fun a => first a (bit s)) shape

def combine (side : Bool) : Machine := .seq (port 27) routine (fuseAllRoutine side)
def load (b : Bool) : Machine :=
  .seq (port 27) (combine (!b)) ((loadCandidates (!b)).toRoutine (port 27))
def stage (b : Bool) := Banks.feed (Second.Direction.load b) walk (port 0) headReg

variable {b : Bool}
theorem stage_runs {a t : State} {wide : WideState} {regs : Fin R_win → Word}
    {k peak n cap : ℕ} (load : (combine (!b)).Runs a t k peak)
    (go : walk.Runs (Banks.store (Function.update regs (win 1) (t.reg (port 1)))
      (fun _ => .nil) t.heap) wide n cap) (eq : wide.heap = t.heap) :
    let input := Banks.store a.reg (scratch regs) a.heap
    let out := Banks.store (candidates (!b) t).reg wide.reg t.heap
    (Second.Direction.stage b).Runs input out (k+19+n) (max peak cap) := by
  have first : (Second.Direction.load b).Runs a (candidates (!b) t) (k+1+15) peak :=
    (Routine.seq_runs (port 27) load (loadCandidates_runs _ _)).mono le_rfl
      (max_le le_rfl load.output_size)
  have next : walk.Runs (Store.put (⟨scratch regs,(candidates (!b) t).heap⟩ : WideState)
      headReg ((candidates (!b) t).reg (port 0))) wide n cap := by
    rw [scratch_set]
    have cur : (candidates (!b) t).reg (port 0) = t.reg (port 1) := by
      simp only [candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),Function.update_self]
    rw [cur];exact go
  have call := Banks.feed_runs _ _ first next
  rw [eq] at call
  exact call.mono (by omega) (max_le (le_max_left ..)
    (max_le (first.output_size.trans (le_max_left ..)) (le_max_right ..)))

end Second.Direction

end DCH.Unified.Merger.TwoPhaseEngine
