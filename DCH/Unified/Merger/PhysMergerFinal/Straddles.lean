module
public import DCH.Unified.Merger.PhysMergerFinal.Payload
public import DCH.Unified.Merger.TwoPhaseEngine.ChildResident
public import DCH.Unified.Merger.TwoPhaseEngine.FrontJobs
public import DCH.Unified.Merger.TwoPhaseEngine.CursorCompatibility
import Mathlib.Tactic

/-! The initialized cursors work simultaneously for the entire stationary
stream. A job which reuses a boundary record must use its original column. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t)

include a

theorem Enclosed.paths :
    ∃ l r, Direct.Cursors w.ext (.ptr a.left.addr) (.ptr a.right.addr) l r := by
  obtain ⟨τ,⟨e,_⟩,bound⟩ := (w.ordered.and a.bounds).exists
  obtain ⟨west,east⟩ := bound e.toSlab
  have lt := west.trans ((e.w.faces.left.trans e.w.faces.right).trans east)
  have pin := front_pinned w.post (base:=w.ext) (fun _ _ rd => rd) b
  obtain ⟨_,_,_,_,paths⟩ := pin.between (e.chains b) a.west a.east lt
  exact ⟨_,_,paths⟩

theorem Enclosed.straddles :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := w.x.family τ b
      ∀ j : Refine.Job S T H, j.z ∈ stream false w.hist →
        j.z.lo.matches τ false j.a → j.z.hi.matches τ true j.d →
        j.a.Ordered j.d ∧ Refine.Straddles w.data (!b) τ t.heap j := by
  filter_upwards [w.ordered,a.bounds] with τ data bound
  obtain ⟨e,_,_,_,_,_,order,_⟩ := data
  intro S T H j mem low high
  obtain ⟨i,k,l,ord,r,before,after,_⟩ := order.stationary_band mem
  have left := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis before low
  have right := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis after high
  obtain ⟨west,east⟩ := bound e.toSlab
  have hit : j.z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  obtain ⟨wl,er⟩ := a.writes.cursors w hit
  refine ⟨Cursor.changed_order (clippedRegion_mono e.fr.shrink H) ord left right,?_⟩
  unfold Refine.Straddles
  rw [Bool.not_not]
  exact ⟨_,a.west,_,a.east,wl,er,west.le.trans (l.trans_eq left),right.symm.trans_le (r.trans east.le)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
