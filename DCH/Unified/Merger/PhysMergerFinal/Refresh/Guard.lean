module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Source
public import DCH.Unified.Merger.PhysMergerFinal.Trim.GuardStep
public import DCH.Unified.Merger.TwoPhaseEngine.StampArchive
import Mathlib.Tactic

/-! Every closed splitter retained after contact has valid guard tests on the clipped stationary lane. No red or blue shadow survives a replacement on its own end. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open SplitterFast (fastSplitter)
variable {S V T : Finset Point} {H L : Finset Shortcut} {i j : SiteEnd S V L}
  {rows : List (SiteInput S)} {mid : SiteData}

theorem update_guards (col : Trim.Colors z mid back)
    (old : z.closed = true → Stamp.Guards τ S V L z)
    (lo : z.lo.matches τ false i) (hi : z.hi.matches τ true j)
    (len : z.keys.length = z.inner.length) (len' : mid.keys.length = mid.inner.length)
    (pts : rows.map SiteInput.p = z.inner.map (Loc.eval τ))
    (ord : rows.Pairwise (fun a b => a.p.1 < b.p.1))
    (other : boundary y (!back) = boundary z (!back))
    (eq : y = update mid back l q) (closed : y.closed = true) :
    Stamp.Guards τ S T H y := by
  subst y
  have cl : mid.closed = true := by cases back <;> exact closed
  intro joined
  have susp : Opening.Retained mid := by cases back <;> exact joined
  obtain ⟨d,tree,tests⟩ := col.guards old lo hi len len' pts ord cl susp
  cases back
  · refine ⟨d,tree,?_⟩
    intro a b left right vs points
    have same : mid.hi = z.hi := other
    change mid.hi.matches τ true b at right
    rw [same] at right
    have blue : j.blueExit = b.blueExit := Stamp.same_exit hi right
    rw [←blue]
    cases a with
    | selected => exact Kind.noConfusion left.1
    | equality => exact tests vs points
  refine ⟨d,tree,?_⟩
  intro a b left right vs points
  have same : mid.lo = z.lo := other
  change mid.lo.matches τ false a at left
  rw [same] at left
  have red : i.redExit = a.redExit := Stamp.same_exit lo left
  rw [←red]
  cases b with
  | selected => exact Kind.noConfusion right.1
  | equality => exact tests vs points

theorem prior_guards (initial : Stamp.GuardedArchive w.x I K)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ z ∈ stream false w.hist, z.closed = true →
      ∀ T H, Stamp.Guards τ (oldInner w τ) T H z := by
  filter_upwards [initial,edit.geometry,w.ordered] with τ guard step data
  obtain ⟨_,_,_,_,_,_,order,_⟩ := data
  intro z mz cl T H
  apply order.retained_guards _ mz cl
  have same := CutList.ticket_other step.1 (by simp : (!b) ≠ b)
  change ∀ z ∈ w.x.archive (!b), z.owner = none →
    Stamp.Guards τ ((painted τ J G).side (!b)).toFinset T H z
  rw [same]
  exact fun z m plain => guard _ z m plain T H

theorem Installed.guards (done : Installed w z y back s n)
    (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (initial : Stamp.GuardedArchive w.x I K) (edit : PerturbedEdit I K b p xs J G flip)
    (proof : ∃ mid l q, Trim.Colors z mid back ∧ mid.keys.length = mid.inner.length ∧
      y = update mid back l q) :
    ∀ᶠ τ in levels, y.closed = true → ∀ T H, Stamp.Guards τ (oldInner w τ) T H y := by
  obtain ⟨mid,l,q,col,len,eq⟩ := proof
  filter_upwards [prior_guards initial edit,w.ordered] with τ old data
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨i,j,state,_,_,_,lo,hi,rows,points,_⟩ :=
    Cursor.stationary_archive ctx.w.faces.part.live order.aligned mem
  intro cl T H
  exact update_guards col (fun yes => old z mem yes _ _) lo hi (a.stationary mem).length len
    points.symm rows.ordered done.other eq cl

variable {a : Enclosed w t} {pre post : List SiteData}

theorem RepairedIn.guards (fixed : RepairedIn a pre z y post back s v n k)
    (mem : z ∈ stream false w.hist) (initial : Stamp.GuardedArchive w.x I K)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, y.closed = true → ∀ T H, Stamp.Guards τ (oldInner w τ) T H y := by
  obtain ⟨mid,_,_,_,l,q,change,colors,_,_,eq,_⟩ := fixed.stage
  exact fixed.installed.guards a mem initial edit ⟨mid,l,q,colors,change.length,eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
