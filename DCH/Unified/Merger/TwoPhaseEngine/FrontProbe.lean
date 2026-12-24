module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseProbe
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post
theorem front_cache {base : Heap} (inc : CertRefine.Seed.Contains ext base)
    (d : Bool) : ∀ v ∈ data.lane d, Access.Cache base v := by
  intro v m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,row,lk,fields,back⟩ := (post.lanes d).cells _ hi
  exact ⟨row,inc _ _ lk,fields 0 (by decide),fields 1 (by decide),fields 2 (by decide),back⟩

open CertRefine Fusion Refine MergerBands MergerCharges ArchiveWindow Second
variable {τ : Params} {base rest : Heap} {start v : State} {regs : Fin R_win → Word}
  {tab : CandidateTable ((painted τ J G).side b).toFinset}
  {blocks : List (HeldSegment ((painted τ J G).side (!b)).toFinset (x.family τ (!b)) tab)}
  {ys zs : List SiteData} {history : Slab τ (frontSource post)}
  {raw : List (Bands τ (frontSource post))}

/-- The first reverse probe uses the actual marked caches, even when
the candidate has nonempty storage and the probe produces two shots. -/
theorem front_probe {mode rel} (recorded : HistoryStack history raw)
    (inc : Seed.Contains ext base)
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (built : Constructed data b τ base zs blocks start regs v ys)
    (layout : Refine.Layout rest v (jobs blocks ys) [])
    {j js} (eq : jobs blocks ys = j::js) :
    let cap := probeLimit start xs.length blocks.length
    ∃ t k sites w g n, ∃ q : PayloadQuery j.state j.a j.d,
      Source data b τ v j w g n ∧ popProbe.Runs v t (k+64) (j.cap v) ∧
      SweepAudit popProbe v t (k+64) cap ∧
      TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)] ∧
      ((∃ y, ∃ stop : PayloadPause q, sites = [y] ∧ Parked data b τ (Phase.ready v w) t j w y stop ∧
        t.reg (port 0) = t.reg (slot (arg 8))) ∨
      (∃ i l r, ∃ free : q.colors.Uncolored (i+1), ∃ c,
        Fork v t j w g n i l r ∧ sites = [l.site,r.site] ∧
        t.reg (port 0) ≠ t.reg (slot (arg 8)) ∧ Fits j c i free.real.2 ∧
        1 +
          probeBudget ((painted τ J G).side b).toFinset j.a.point.1 c.origin.1 + probeBudget ((painted τ J G).side b).toFinset c.origin.1 j.d.point.1 ≤ j.budget)) := by
  exact built.probe_runs recorded.repaired recorded.packet stack (history.chains b).1
    (front_pinned post inc b) (front_cache post inc b)
    (fun k m => (history.fr.rev k m).shrink history.fr.shrink Set.Subset.rfl) layout eq

end DCH.Unified.Merger.TwoPhaseEngine
