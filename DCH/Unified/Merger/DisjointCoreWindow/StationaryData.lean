module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue CutList DisjointCoreTwoPhase
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem headers_length (zs : List SiteData) (b : Bool) {ys ws : List SiteData}
    (both : ws.Perm zs) (headers : (ys.map SiteData.addr).Perm (ws.map SiteData.addr)) :
    ys.length = (side zs (!b)).length + (side zs b).length := by
  have eq := headers.length_eq
  simp only [List.length_map,both.length_eq] at eq
  have n := side_card zs
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

/-- The unfiltered splice data still counts the headers destroyed by the
edited-side destructor. Its permutation cannot describe just the survivors. -/
theorem original_headers {d : WindowData} {y : DisjointCoreTwoPhase.State}
    {ys : List SiteData} {credit : ℕ}
    (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s)
    (old : d.windowSites = queueSites x v) (frame : OpenedFrame y d J G credit ys)
    (reuse : (ys.map SiteData.addr).Perm ((side zs (!b)).map SiteData.addr)) :
    side zs b = [] := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  have size := headers_length zs b (old.symm ▸ route.order.symm : d.windowSites.Perm zs) frame.headers
  have le := reuse.length_eq
  simp only [List.length_map] at le
  exact List.length_eq_zero_iff.mp (by omega)

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
