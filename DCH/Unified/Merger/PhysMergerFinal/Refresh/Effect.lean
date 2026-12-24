module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Installed
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.RetireCost
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Stationary
import Mathlib.Tactic

/-! Bridge the current worklist boundaries to the initial refinement
certificate, including contact with the far bound and full exhaustion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open TreeSplitter OracleArray
open ContactBand (Change Shifted)

theorem Installed.shifted (done : Installed w z y back s n)
    (mem : z ∈ stream false w.hist) (lost : w.Decides z back .nil) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ),
      (boundary y back).matches τ back (.equality e) ∧
        ∀ (l : Change w τ i) (r : Change w τ j), Shifted back l.current r.current e τ y := by
  filter_upwards [ContactBand.support mem lost,done.current] with τ ok ready
  intro i j lo hi
  obtain ⟨e,q,range,above,_,match_,shape,_⟩ := ready i j lo hi
  exact ⟨e,match_,ok i j lo hi e range above y shape⟩

variable {S T U : Finset Point} {H : Finset Shortcut} {a d : InitialEnd S T U H}

theorem abandoned (model : RoofSite S T U H a.point.1 d.point.1)
    (rev : Retire.Reversed S U a.point.1 d.point.1)
    (W : EdgeWindows S U) (read : ℝ → SiteInput S) (tree : TreeSplitter.Open ℝ)
    (arr : Slice (SiteInput S)) :
    let bands := [Retire.piece S T H a.point.1 d.point.1]
    InitialRun W read a d tree bands ∧ PayloadInitial W a d arr bands := by
  cases a with
  | fixed q =>
    have low := model.endpoint_height q ⟨le_rfl,rev.width.le⟩
    exact ((rev.strict _ ⟨le_rfl,rev.width.le⟩).not_ge low).elim
  | inverted p left high =>
    cases d with
    | fixed q =>
      have last := model.endpoint_height q ⟨rev.width.le,le_rfl⟩
      exact ((rev.strict _ ⟨rev.width.le,le_rfl⟩).not_ge last).elim
    | inverted q right above =>
      obtain ⟨run,miss⟩ := rev.initial (p:=p) (q:=q) (read:=read) (tree:=tree)
        model left right W false
      exact ⟨run,.allLeft _ _ rev.width miss rev.strict⟩

theorem lost_runs (gone : Retire.Lost w z back n) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∀ (l : Change w τ i) (r : Change w τ j),
      let S := oldInner w τ
      let T := edited w τ
      let H := family w τ
      let bands := [Retire.piece S T H i.point.1 j.point.1]
      ∀ (W : EdgeWindows S (discretize T H)) (read : ℝ → SiteInput S) (tree : TreeSplitter.Open ℝ)
          (arr : Slice (SiteInput S)),
        InitialRun W read l.current r.current tree bands ∧ PayloadInitial W l.current r.current arr bands := by
  filter_upwards [gone] with τ cert
  intro i j lo hi l r S T H bands W read tree arr
  have hit := cert i j lo hi
  have model := hit.model
  have rev := hit.reversed
  rw [←l.point,←r.point] at model rev
  have ok := abandoned (a:=l.current) (d:=r.current) model rev W read tree arr
  dsimp only at ok
  rw [l.point,r.point] at ok
  exact ok

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
