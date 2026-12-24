module
public import DCH.Unified.Merger.DisjointCoreWindow.StationaryResume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue CutList PacketSite Overlay DisjointCoreTwoPhase
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs tail : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {z : SiteData}
  {S V T : Finset Point} {H : Finset Shortcut} {band : SiteBand S V H}

def reopenBand (d : Bool) : Routine R_win 10 :=
  .seq (win 8) (prepareBand.toRoutine (win 8)) ((reopenSingle d).bank spare)

/-- Restore a single suspended tree in place, recording the exact historical
move count charged to the open tree. The old suspension header is released. -/
theorem reopenBand_runs (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v s t)
    (first : side zs (!b) = z :: tail)
    (regs : Cursor.BandRegisters (windowBank t) (data.lane b) T band)
    (single : Suspended z false) :
    ∃ q, ∃ y : SiteData, ∃ m, (reopenBand (!b)).Runs t q 73 t.size ∧
      (∃ i, z.handle = .ptr i ∧ i ∉ q.heap ∧ q.heap.keys = t.heap.keys.erase i) ∧
      q.reg (win 4) = front (tail.map SiteData.addr) ∧
      y.addr = z.addr ∧ y.inner = z.inner ∧ y.polarity = !b ∧ y.closed = false ∧
      (∃ l u n, Rep y.handle l u y.entries n y.storage ∧
        y.splitterPhi = fastSplitter.openPhi y.entries n) ∧
      OpeningStops q.heap (data.lane b) T band y ∧ m ≤ 4*z.entries.length+4 ∧
      siteReserve y = siteReserve z + rate_sp*(K_step*m) ∧
      (archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve (y::tail) ≤ x.reserve + C_win_res * (1+xs.length) ↔
        rate_sp*(K_step*m) ≤ archiveReserve (side zs b) + C_win_res * (1+xs.length)) := by
  obtain ⟨k,h,rest,go,hp,input,head,last,west,east⟩ := prepareBand_runs out first regs
  obtain ⟨q,run,post,root,n,tree,l,u,m,rep,rd,le,pay⟩ := reopenSingle_exact input single (!b)
  let ext := k.extra (R:=124) (K:=spare)
  have call := (reopenSingle (!b)).bank_runs ext run
  rw [show (windowBank k).extend ext = k from Store.extend_base _] at call
  let y := opened z (!b) z.inner z.keys root n tree
  obtain ⟨i,handle,off,eq⟩ := post.released
  change q.heap.keys = k.heap.keys.erase i at eq
  rw [hp] at eq
  refine ⟨q.extend ext,y,m,(Routine.seq_runs (win 8) go call).mono le_rfl
    (max_le le_rfl go.output_size),⟨i,handle,off,eq⟩,?_,rfl,rfl,rfl,rfl,
    ⟨l,u,n,rep,rfl⟩,?_,le,pay,?_⟩
  · simpa [Store.extend,win] using post.next
  · change Cursor.At q.heap y l u _ (k.reg (win 33)) (k.reg (win 34))
      (k.reg (win 35)) (k.reg (win 36)) at rd
    rw [head,last,west,east] at rd
    exact Cursor.stops (next:=front (tail.map SiteData.addr)) ⟨_,_,rd⟩
  have balance := out.station.balance
  rw [first] at balance
  change siteReserve y = _ at pay
  simp only [archiveReserve,List.map_cons,List.sum_cons] at balance ⊢
  omega

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
