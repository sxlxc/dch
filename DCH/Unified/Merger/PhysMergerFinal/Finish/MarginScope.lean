module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginTails
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginDetach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}


namespace Margin
open TwoPhaseEngine
open ArchivePath (both)
variable {pre post : List ℕ} {base : Heap}
  {job : Start.Work root I J K G u b flip p xs h f src out}

structure Scope (job : Start.Work root I J K G u b flip p xs h f src out) where
  us : List SiteData
  vs : List SiteData
  l : List ℕ
  r : List ℕ
  recorded : ArchivePath.State
  base : Heap
  ext : Heap
  left : job.l = l ++ us.map SiteData.addr
  right : job.right = vs.map SiteData.addr ++ r
  sub : us ++ vs ⊆ job.data.both
  retired : Region job.ext base (tails (us ++ vs))
  cut : Detached job.data root base ext l ((us ++ vs).map SiteData.addr) r
  process : ∃ g, Removed job.data root base g l ((us ++ vs).map SiteData.addr) r ∧
    Region g ext ((us ++ vs).map SiteData.addr)
  saved : Extract.Saved recorded base root l ((us ++ vs).map SiteData.addr) r

namespace Scope
variable (a : Scope job)

def gone := a.us ++ a.vs
def data := drop job.data (a.gone.map SiteData.addr)

theorem domain (i : ℕ) :
    i ∈ a.ext ↔ i ∈ job.ext ∧ i ∉ a.gone.flatMap SiteData.ids := by
  have apart (i : ℕ) : i ∈ job.ext ↔ i ∈ tails a.gone ∨ i ∈ a.base := a.retired.domain i
  have dis := a.retired.free i
  have mem : i ∈ a.gone.flatMap SiteData.ids ↔
      i ∈ a.gone.map SiteData.addr ∨ i ∈ tails a.gone := by
    simp only [tails,List.mem_flatMap,List.mem_map,SiteData.ids]
    grind
  rw [a.cut.domain,apart,mem]
  unfold gone
  tauto

theorem read {i : ℕ} (ne : i ≠ root)
    (off : i ∉ job.data.both.flatMap SiteData.ids) :
    a.ext.lookup i = job.ext.lookup i := by
  have no : i ∉ both (ArchivePath.archives job.data) := by
    rw [ArchivePath.both_eq]
    exact fun m => off ((address_list _).subset m)
  exact (a.cut.same i ne no).trans (off_read a.retired (fun m => off (tails_sub a.sub m)))

end Scope
end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
