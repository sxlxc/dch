module

public import DCH.Unified.JoinDelete.Join
import Mathlib.Tactic

/-! Final assembly of the physical `PhysJoinDelete M` implementation (Paper Theorem 5)
from `Block.lean` (`makeSet`, `reclaim`), `DeleteTop.lean` (`delete`), and `Join.lean` (`join`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger

/-- The unified, depth-independent `PhysJoinDelete M` implementation at uniform field width
`F = 10` over any `PhysMerger`. -/
def physJoinDelete (M : PhysMerger) : PhysJoinDelete M where
  regs := TopRegs M
  hregs := ten_le_topRegs M
  makeSet := (makeSetCode M).bank 4
  join := joinCode M
  delete := deleteCode M
  reclaim := (reclaimCode M).bank 4
  C := joinConst M
  hC := by unfold joinConst; omega
  Rep := BlockRep M
  live_sub_hist := BlockRep.live_sub_hist
  hist_le_weight := BlockRep.hist_le_weight
  live_space hr :=
    (BlockRep.live_space hr).trans (Nat.mul_le_mul_right _ (jdConst_le_joinConst M))
  base_disjoint := BlockRep.base_disjoint
  handle_mem := BlockRep.handle_mem
  rep_congr_dir := BlockRep.rep_congr_dir
  closed_ptrs := BlockRep.closed_ptrs
  root_chain := BlockRep.root_chain
  makeSet_runs d p s frame hheap hdir hr0 := by
    obtain ⟨tb, owned, root, hnd, phi, work, hrun, htHeap, hdis, hr9, hr8, hrep, hwork⟩ :=
      makeSet_runs M d p s.base frame hheap hdir hr0
    have hjd := jdConst_le_joinConst M
    exact ⟨tb.extend s.extra, owned, root, hnd, phi, work,
      (bank4_runs hrun).mono le_rfl (by omega),
      htHeap, hdis, hr9, hr8, hrep, by omega⟩
  join_runs := join_runs M
  delete_runs d root handle H S weight phi p s owned frame hrep hp hheap hdis hdir hr9 hr0 := by
    obtain ⟨t, owned', outRows, H', phi', work, outAddrs, hrun, htHeap,
        hdisOF, hdisOutF, hdisOOut, houtKeys, houtNd, htR9, hHsub, hrep', hHid, hVis, hwork⟩ :=
      delete_runs M d root handle H S weight phi p s owned frame hrep hp hheap hdis hdir hr9 hr0
    have hjd := jdConst_le_joinConst M
    have hmulW := Nat.mul_le_mul_right (1 + weight) hjd
    have hmulR := Nat.mul_le_mul_right (1 + (DCH.JoinDelete.newlyVisible S (S.erase p)).length) hjd
    exact ⟨t, owned', outRows, H', phi', work, outAddrs,
      hrun.mono le_rfl (by omega),
      htHeap, hdisOF, hdisOutF, hdisOOut, houtKeys, houtNd, htR9, hHsub, hrep', hHid, hVis,
      by omega⟩
  reclaim_runs d root handle H S weight phi s owned frame hrep hheap hdis hr9 := by
    obtain ⟨tb, work, hrun, htHeap, hwork⟩ :=
      reclaim_runs M hrep (s := s.base) hheap hdis hr9
    have hmul := Nat.mul_le_mul_right (1 + owned.keys.card) (jdConst_le_joinConst M)
    exact ⟨tb.extend s.extra, work, bank4_runs hrun, htHeap, hwork.trans hmul⟩

end DCH.Unified.JoinDelete
