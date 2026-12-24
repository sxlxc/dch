module
public import DCH.Unified.Merger.DisjointCoreWindow.CandidateWinner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {ps : MarkList}

def AllOwners (x : Data) (b : Bool) (a : Anchors) (lo hi : Loc) (qs : List TaggedPoint) :=
  ∀ᶠ τ in levels, ∀ q ∈ qs, ∀ c ∈ x.cuts b,
    winnerWord x lo a.pivot hi q = .ptr c.addr ↔ Above τ c q

theorem allOwners
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) :
    AllOwners x b a lo hi (packet flip b xs) := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  unfold AllOwners
  filter_upwards [splice_geometry out edit,edit.geometry,packet_signs live.graph prep.logic b flip xs]
    with τ spec step signs
  obtain ⟨view,tst,fresh⟩ := spec
  intro q mq c mc
  apply tst.winner live.graph (ticket_shrink step.1 b) _ (signs _ mq) mc
  exact List.mem_append_left _ (List.mem_append_right _ (fresh.symm ▸ List.mem_map_of_mem mq))

def flag (x : Data) (a : Anchors) (lo hi : Loc) (ps : MarkList) :=
  let l := choiceOf x lo
  let m := choiceOf x a.pivot
  let r := choiceOf x hi
  centerSurvived (dropSame l m) m (third l m r) ps

theorem markAllCandidates_runs
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip)
    (pts : ps.map Prod.snd = packet flip b xs)
    (cur : s.reg (win 34) = patchNextWord ps)
    (patch : PatchListRows s.heap (patchNextWord ps) ps)
    (left : CandStored s.heap (s.reg (win 45)) (choiceOf x lo))
    (mid : CandStored s.heap (s.reg (win 46)) (choiceOf x a.pivot))
    (right : CandStored s.heap (s.reg (win 47)) (choiceOf x hi)) :
    ∃ t, markDistinctRoutine.Runs s t (27 + xs.length * (99 + 3 * predClock polyOrient)) s.size ∧
      Marked (choiceOf x lo) (choiceOf x a.pivot) (choiceOf x hi) s.heap t.heap ps ∧
      t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi ps then 1 else 0) ∧
      (∀ i, t.reg (win i) = s.reg (win i)) ∧
      ∀ᶠ τ in levels, ∀ z ∈ ps, ∃ row, t.heap.lookup z.1 = some row ∧
        ∀ c ∈ x.cuts b, row 3 = .ptr c.addr ↔ Above τ c z.2 := by
  obtain ⟨t,run,post,bit,regs⟩ := markDistinctRoutine_runs cur patch left mid right
  have len : ps.length = xs.length := by simpa [packet] using congrArg List.length pts
  rw [len,show markStepClock + 2 = 99 + 3 * predClock polyOrient by unfold markStepClock;omega] at run
  refine ⟨t,run,post,bit,regs,?_⟩
  filter_upwards [allOwners out edit] with τ spec
  intro z mz
  obtain ⟨row,_,rd⟩ := post.rows z mz
  refine ⟨_,rd,fun c mc => ?_⟩
  rw [Function.update_self]
  exact spec _ (pts ▸ List.mem_map_of_mem mz) _ mc

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
