module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Effect
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Interior
import Mathlib.Tactic

/-! An installed hit leaves a strictly positive interval for the remaining splitter. -/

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


open ContactBand (Change Shifted)

theorem Installed.strict (done : Installed w z y back s n)
    (mem : z ∈ stream false w.hist) (lost : w.Decides z back .nil) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ),
      (boundary y back).matches τ back (.equality e) ∧
      e.point.1 ∈ Set.Ioo i.point.1 j.point.1 ∧
      ∀ (l : Change w τ i) (r : Change w τ j), Shifted back l.current r.current e τ y := by
  filter_upwards [ContactBand.support mem lost,ContactBand.contact_strict mem,done.current]
    with τ ok pos ready
  intro i j lo hi
  obtain ⟨e,q,range,above,res,match_,shape,_⟩ := ready i j lo hi
  exact ⟨e,match_,pos i j lo hi back e s q range above res,ok i j lo hi e range above y shape⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
