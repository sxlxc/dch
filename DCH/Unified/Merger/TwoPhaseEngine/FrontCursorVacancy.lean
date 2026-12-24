module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y z : State} {o : Heap} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {site : SiteData}

/-- Relinking the worklist changes field nine only. The opening leaves
both stationary cursor fields null. -/
theorem OpenOrder.null_stationary_cursor (order : OpenOrder e v y hist m gone)
    (sp : Split z.heap o y.heap) (mem : site ∈ stream false hist) :
    field z.heap site.addr 7 = .nil ∧ field z.heap site.addr 8 = .nil := by
  obtain ⟨table,blank,batch⟩ := order.cursorTable
  have addr : site.addr ∈ e.toSlab.ids := by
    rw [←order.ids]
    exact List.mem_map_of_mem ((collect hist).symm.subset (List.mem_append_left _ mem))
  have all (zs ys : List SiteData) (n m : ℕ) (gone : Finset ℕ)
      (batch : Opening.Batch v.heap table n zs ys m gone) (mem : site ∈ ys) :
      ∃ a d w, v.heap.lookup site.addr = some (siteRow site a d .nil .nil w) := by
    induction batch with
    | nil => contradiction
    | @cons n s t zs ys m k a b change row rest ih =>
      rcases List.mem_cons.mp mem with rfl|mem
      · obtain ⟨a,d,at_,_⟩ := row.rows
        rw [blank n] at at_
        exact ⟨a,d,_,at_.site⟩
      exact ih mem
  obtain ⟨p,q,next,rd⟩ := all _ _ _ _ _ batch mem
  obtain ⟨next',updated⟩ := order.order.rows _ addr _ rd
  have live := (swapSplit sp).read updated
  simp [field,live,siteRow]

private theorem stationary_of_above {S V : Finset Point} {H L : Finset Shortcut}
    {tab : CandidateTable S} {a d : SiteEnd S V H} {view : SpliceView} {c : ℝ}
    (sites : Sites tab a d) {hist : List (Bool × SiteData)}
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (inside : a.point.1 < c ∧ c < d.point.1)
    (above : roof (UpperChain S) c < roof (UpperChain (discretize V H)) c)
    (span : InnerSpan (UpperChain (discretize V H)) c) :
    ∃ z, z ∈ stream false hist := by
  induction sites generalizing hist with
  | done => exact (inside.1.not_ge inside.2.le).elim
  | step cell tail ih =>
    cases aligned with
    | @cons _ rz _ rest row more =>
      obtain ⟨tag,z⟩ := rz
      cases cell with
      | forward =>
        cases tag
        · exact ⟨z,List.mem_cons_self⟩
        exact row.elim
      | reverse l r width below =>
        cases tag
        · exact row.elim
        have left : r.point.1 < c := by
          rcases lt_trichotomy c r.point.1 with lt|eq|gt
          · exact (above.asymm (below c ⟨inside.1,lt⟩)).elim
          · exfalso
            rw [eq,←r.height] at above
            rw [eq] at span
            apply r.facing.2
            rw [←discretize_exact]
            exact interior_iff_roof.mpr ⟨span,above⟩
          exact gt
        obtain ⟨w,mem⟩ := ih more ⟨left,inside.2⟩
        exact ⟨w,mem⟩

theorem OpenOrder.stationary_exists (order : OpenOrder e v y hist m gone)
    (visible : e.view.old ∈ upperVertices
      (((painted τ J G).side (!b)).toFinset ∪ ((painted τ I K).side b).toFinset : Finset Point)) :
    ∃ z, z ∈ stream false hist := by
  apply stationary_of_above e.w.faces.part.live order.aligned
    ⟨e.w.faces.left,e.w.faces.right⟩ (pivot_above e.w visible)
  rw [discretize_innerSpan]
  exact span_before e.fr.shrink (e.fr.domain _ ⟨e.w.faces.left.le,e.w.faces.right.le⟩).2

theorem OpenOrder.stationary_exists_eventually
    {u u' : Name} {h owned ext : Heap} {s t : SpineFront.FrontMem} {a : Anchors}
    {x data : Data} {lo hi : Loc} {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
    (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l right vs)
    (change : PerturbedEdit I K b p xs J G flip) {v y hist m gone}
    (opened : ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post), OpenOrder e.toEngineInput v y hist m gone) :
    ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post), OpenOrder e.toEngineInput v y hist m gone ∧
      ∃ site, site ∈ stream false hist := by
  filter_upwards [opened,change.geometry] with τ ready step
  obtain ⟨e,order⟩ := ready
  have visible : e.view.old ∈ upperVertices
      (((painted τ J G).side (!b)).toFinset ∪ ((painted τ I K).side b).toFinset : Finset Point) := by
    rw [ticket_other step.1 (by simp : (!b) ≠ b),e.old]
    cases b
    · rw [Finset.union_comm];exact mem_upperChain.mp step.1.edit.exposed
    exact mem_upperChain.mp step.1.edit.exposed
  exact ⟨e,order,order.stationary_exists visible⟩

open MergerBands

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}

/-- The heap emitted by the ordered opening contains a stationary site
whose two cursor fields are null on the entire tail of levels. -/
theorem front_stationary_cursor_gap
    (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
      a lo hi rows l right vs)
    (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) :
    let patch := (frontSource post).patch
    ∃ (v : Opening.Mem) (y z : State), ∃ hist k,
      (orderedPatch b).Runs (frontSweep t patch.west patch.east)
        (Banks.store (Banks.store v.reg y.reg y.heap).reg z.reg z.heap) k
        (t.size + ColumnRay.C_col_space*(3+xs.length)) ∧
      (∃ site, site ∈ stream false hist) ∧
      ∀ site ∈ stream false hist,
      field z.heap site.addr 7 = .nil ∧ field z.heap site.addr 8 = .nil := by
  intro patch
  obtain ⟨v,y,z,hist,m,gone,_,o,_,k,run,_,_,sp,_,_,_,_,_,_,_,ordered⟩ :=
    frontOrderedPatch_runs post legal
  have opened : ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
      OpenOrder e.toEngineInput v y hist m gone := by
    filter_upwards [ordered] with τ ready
    obtain ⟨e,_,_,_,_,_,order,_⟩ := ready
    exact ⟨e,order⟩
  obtain ⟨_,_,order,site,mem⟩ := (OpenOrder.stationary_exists_eventually post change opened).exists
  exact ⟨v,y,z,hist,k,run,⟨site,mem⟩,fun _ hit => order.null_stationary_cursor (o:=o) sp hit⟩

end DCH.Unified.Merger.TwoPhaseEngine
