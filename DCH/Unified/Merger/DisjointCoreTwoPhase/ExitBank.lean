module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseBank
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExactOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Fusion Engine GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
open scoped Classical

variable {side : Bool}

variable {s u v w : State} {d : WindowData} {I J : Inputs} {K G : Finset Point}
    {old r p i : ℕ} {xs ys jobs kept : List SiteData} {a b : Phase.Queue} {f : Heap}

structure ExitBank (s v : State) : Prop where
  retired : saved v retiredSlot = .nil
  directory : saved v (cell 33) = saved s (cell 33)
  divider : saved v (Emit.source 2) = saved s (Emit.source 2)

theorem phaseOne_to_fuse_mixed (side : Bool) (input : OpenedFrame s d J G old xs)
    (first : PhaseResult s u xs a r p i)
    (rows : Mixed f u.heap (front (a.done.map SiteData.addr)) a.done jobs kept) :
    ∃ v js g zs ys k, (packAndFuse side).Runs u v k (u.size + space js) ∧
      Fused side v g js zs ys ∧ Retained f .nil g (saved v (cell 31)) kept.reverse ∧
      jobs.reverse.Forall₂ Represents js ∧ ExitBank s (candidates side v) ∧
      saved (candidates side v) (Emit.source 3) = saved u (Emit.source 3) ∧
      k + archiveReserve zs + archiveReserve ys + archiveReserve kept.reverse ≤
        archiveReserve a.done + 110*a.done.length + charges js + 13 := by
  have seen := first.visited
  rw [← seen.cursor input.initial] at rows
  obtain ⟨t,js,g,one,sz,out,ret,rep,budget,_,_,pack⟩ :=
    packAll_handles_all rows (seen.zero input.zero)
      ((seen.fixed _ (by decide) (by decide)).trans input.retained_nil)
  obtain ⟨h,tape,split⟩ := out.rows
  obtain ⟨v,zs,ys,k,two,made,_,_,stop,list,chain,nil,bank,fee⟩ :=
    fuseAllRoutine_runs side tape split out.paths
  have save := bank.trans (preserved_candidates side v)
  have fixed (i) (hi : Protected i) (c : i ≠ cell 25) (n : i ≠ cell 31) :=
    (save i hi).trans (pack i hi.1 c n)
  refine ⟨v,js,g,zs,ys,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),
    ⟨made,stop,list,chain,nil⟩,by rw [bank _ (by unfold Protected;decide)];exact ret,rep,
    ⟨?_,?_,?_⟩,?_,by omega⟩
  · rw [fixed _ (by unfold Protected;decide) (by decide) (by decide),
      seen.fixed _ (by decide) (by decide),input.retired_nil]
  · rw [fixed _ (by unfold Protected;decide) (by decide) (by decide),
      seen.fixed _ (by decide) (by decide)]
  · rw [fixed _ (by unfold Protected;decide) (by decide) (by decide),
      seen.fixed _ (by decide) (by decide)]
  exact fixed _ (by unfold Protected;decide) (by decide) (by decide)

theorem ExitBank.after (bank : ExitBank s v) (last : Phase.Reach v ys w b) : ExitBank s w := by
  refine ⟨(last.fixed _ (by decide) (by decide)).trans bank.retired,
    (last.fixed _ (by decide) (by decide)).trans bank.directory,
    (last.fixed _ (by decide) (by decide)).trans bank.divider⟩

theorem ExitBank.reclaimed (bank : ExitBank s w) : Cleanup.Retired w w.heap 0 :=
  ⟨∅,⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,by
    change Cleanup.retired.owns (saved w retiredSlot) _
    rw [bank.retired]
    exact Chain.nil,rfl⟩

theorem phaseTwo_to_cleanup_rows {raw : List Event} {pool : Finset Point} {base phy : Heap}
    (input : OpenedFrame s d J G old xs) (bank : ExitBank s v) (last : Phase.Reach v ys w b)
    (stream : LocalSearch.Stream w.heap phy pool d.entries raw)
    (head : saved w (Emit.source 3) = headE raw) (nd : (raw.map Event.slot).Nodup)
    (geo : ∀ᶠ τ in levels, Emit.Occurrences raw τ (painted τ I K) (painted τ J G))
    (events : Split w.heap (Emit.eventHeap raw) base) (dir : Split base d.directory phy) :
    Cleanup.Pending w w.heap phy 0 pool d.entries raw I J K G ∧
      DirectoryAt w w.heap phy d.directory d.entries raw := by
  have fields := bank.after last
  have tape : DisjointCoreWindow.SavedTape d.directory (saved w (cell 33)) d.entries := by
    rw [fields.directory,input.directory];exact input.records
  have part : Split w.heap ∅ w.heap := ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩
  have dead : Cleanup.RetiredSites ∅ (saved w retiredSlot) [] := by rw [fields.retired];exact .nil
  obtain ⟨pre,data,_⟩ := Cleanup.pending_of_lists part dead stream head nd geo tape events dir
  exact ⟨pre,data⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
