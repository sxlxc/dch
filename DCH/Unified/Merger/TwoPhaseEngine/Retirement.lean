module
public import DCH.Unified.Merger.TwoPhaseEngine.OpenStationary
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


open DCH.Unified.JoinDelete SideQueue Opening RetireQueue

def retireReversed : Routine R_win 10 :=
  .seq (win 8) (rCopy (Handoff.cell 8) (RetireQueue.bank 0))
    (RegisterMap.program destructor.code RetireQueue.bank)

variable {v : Mem} {x : Data} {zs ys : List SiteData}

theorem retireReversed_runs (ptr : v.reg (Handoff.cell 8) = first zs)
    (rows : WindowQueue.Rows v.heap zs) (uniq : (zs.flatMap SiteData.ids).Nodup)
    (live : ∀ z ∈ zs, z.owner = none ∧ CutList.ClosedSite x v.heap z)
    (small : zs.length ≤ 32) :
    ∃ t, retireReversed.Runs v t (fixedCost + archiveReserve zs + 2) v.size ∧
      t.heap.keys = v.heap.keys \ (zs.flatMap SiteData.ids).toFinset ∧
      (∀ i ∈ zs.flatMap SiteData.ids, i ∈ v.heap) ∧
      ∀ i ∉ zs.flatMap SiteData.ids, t.heap.lookup i = v.heap.lookup i := by
  obtain ⟨a,frag,own⟩ := queue_fragment rows uniq live
  obtain ⟨f,sp,away⟩ := DisjointCoreFront.separate frag.read
  let u := v.put (RetireQueue.bank 0) (v.reg (Handoff.cell 8))
  let y := RegisterMap.gather RetireQueue.bank u
  have pos : y.reg 0 = front (zs.map SiteData.addr) := by
    change u.reg (RetireQueue.bank 0) = _
    simp [u,Store.put,ptr,first]
  obtain ⟨w,go,hp⟩ := destructor.sound y (pos.symm ▸ own) sp.eq sp.sep
  have free := RegisterMap.runs _ RetireQueue.bank u.reg go
  unfold y at free
  rw [RegisterMap.store_gather] at free
  have copy := rCopy_runs v (Handoff.cell 8) (RetireQueue.bank 0)
  refine ⟨_,(Routine.seq_runs (win 8) copy free).mono ?_ (max_le le_rfl le_rfl),?_,?_,?_⟩
  · have := queue_cost live small frag;omega
  · change w.heap.keys = _
    rw [hp,sp.eq,Finmap.keys_union]
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset,Finmap.mem_keys,←frag.mem]
    exact ⟨fun m => ⟨.inr m,fun hit => sp.sep i hit m⟩,fun h => h.1.resolve_left h.2⟩
  · intro i hit;rw [sp.eq,Finmap.mem_union];exact .inl ((frag.mem _).mpr hit)
  intro i off
  change w.heap.lookup i = _
  rw [hp,sp.eq,Finmap.lookup_union_right (mt (frag.mem _).mp off)]

theorem moveBatch {h g : Heap} {table : ℕ → Cursor.Ends} {n m : ℕ} {gone : Finset ℕ}
    (batch : Batch h table n zs ys m gone)
    (keep : ∀ i ∈ zs.flatMap SiteData.ids, g.lookup i = h.lookup i) :
    Batch g table n zs ys m gone := by
  induction batch with
  | nil => exact .nil _
  | cons ch row _ ih =>
    exact .cons ch (row.move fun i hit => keep i (List.mem_append_left _ ((ch.ids _).mp hit).1))
      (ih fun i hit => keep i (List.mem_append_right _ hit))

end DCH.Unified.Merger.TwoPhaseEngine
