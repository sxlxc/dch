module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontOpened
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Opening

def ReleasesAll (P : Routine R_win 10) (s t : Mem) (work peak : ℕ) (ids : Finset ℕ) :=
  ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
    call.time ≤ work ∧ call.space ≤ peak ∧
    ∀ i ∈ ids, ∃ u ∈ call.states, RetireQueue.Releases u i

open SideQueue CutList RetireQueue SearchBounds DisjointCoreTwoPhase
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.locators (d : Bool) (l : Loc) (mem : l ∈ data.lane d) :
    (∃ row, t.heap.lookup l.cache = some row ∧ row 6 = .ptr l.addr) ∧
    (∃ row, t.heap.lookup l.node = some row ∧ row 7 = .ptr l.addr) ∧
    ∃ rec_, IndexedLoc t.heap l rec_ := by
  obtain ⟨_,⟨j,tag⟩,all⟩ := out.paths d
  obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read tag eq
  exact ⟨(all _ mem).1,⟨_,lk,rfl⟩,(all _ mem).2⟩

theorem Scanned.releases :
    let dead := (side zs b).flatMap SiteData.ids
    t.heap.keys = q.heap.keys \ (dead.toFinset ∪ gone) ∧
    Disjoint dead.toFinset gone ∧
    dead.length ≤ fixedCost + archiveReserve (side zs b) + 39 ∧
    (∃ mid, s.heap = mid.heap ∧ ReleasesAll (RetireQueue.stage b) q mid
      (fixedCost + archiveReserve (side zs b) + 39) q.size dead.toFinset) ∧
    ReleasesAll openWindowRoutine s t 2673 s.size gone := by
  obtain ⟨mid,run,st,hp⟩ := out.edit.retirement
  have rm := out.edit.station.released
  have left : s.heap.keys = q.heap.keys \ ((side zs b).flatMap SiteData.ids).toFinset := by
    ext i
    rw [Finset.mem_sdiff,List.mem_toFinset,Finmap.mem_keys,Finmap.mem_keys]
    by_cases hit : i ∈ (side zs b).flatMap SiteData.ids
    · exact iff_of_false (rm.2.1 _ hit).2 (fun m => m.2 hit)
    rw [Finmap.mem_iff,rm.2.2 _ hit,Finmap.mem_iff]
    exact ⟨fun h => ⟨h,hit⟩,And.left⟩
  refine ⟨?_,Finset.disjoint_left.mpr ?_,st.release_cost out.edit.edit run,
    ⟨mid,hp,?_⟩,out.log.release out.run⟩
  · rw [out.log.domain,left];ext;simp;tauto
  · intro i m n
    exact (rm.2.1 _ (List.mem_toFinset.mp m)).2 (out.log.owned _ n).1
  obtain ⟨last,halt,call,time,peak,_,_,released,check⟩ := audit run
  refine ⟨last,halt,call,time,peak,?_⟩
  intro i hit
  obtain ⟨before,after⟩ := st.released.2.1 i (List.mem_toFinset.mp hit)
  exact (released i).mp (check i (.inl before) after)

end DCH.Unified.Merger.DisjointCoreWindow
