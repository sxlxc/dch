module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Strict
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Source
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Trail
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Reading
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Flanks
import Mathlib.Tactic

/-! Rewriting selected-ray exits changes a descriptor, preserving the
stored payload. A crossing whose flag is clear already matches its new column. -/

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


open Launch (StampedAt Trail)
open ContactBand (Left Right)
open Refine (Job Pending Straddles)

variable {a : Enclosed w t} {g : Heap} {x : SiteData}

abbrev Current (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  SiteEnd (oldInner w τ) (edited w τ) (family w τ)

abbrev Task (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  Job (oldInner w τ) (edited w τ) (family w τ)

structure Next (a : Enclosed w t) (g : Heap) (τ : Params) (y x : SiteData) : Prop where
  reverse : y ∈ stream true w.hist → x = y ∧ ClosedSite w.x g x
  inner : x.inner = y.inner
  keys : x.keys = y.keys
  payload : y.polarity = !b → StampedAt a g x
  fixed : y.polarity = !b → ∀ back, (boundary y back).kind = .equality →
    boundary x back = boundary y back
  selected : y.polarity = !b → ∀ back, (boundary y back).kind = .established →
    ∀ i : End w τ, (boundary y back).matches τ back i →
      ∃ d : Current w τ, (boundary x back).matches τ back d ∧ d.point = i.point

structure Ready (a : Enclosed w t) (g : Heap) (τ : Params) (j : Task w τ) : Prop where
  payload : StampedAt a g j.z
  pending : Refine.Pending w.data (!b) τ j
  left : Left (oldInner w τ) (edited w τ) j.a.point
  right : Right (oldInner w τ) (edited w τ) j.d.point
  model : RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
      (family w τ) j.a.point.1 j.d.point.1
  straddles : Straddles w.data (!b) τ g j

theorem polarity (pay : StampedAt a g y) : y.polarity = !b :=
  Handoff.same_polarity (z:={y with polarity := !b,leftUsed := false,rightUsed := false})
    (congrArg Prod.fst pay.flags)

theorem Next.keep (edit : Next a g τ y x) (side : y.polarity = !b)
    {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
    (line : (boundary y back).matches τ back (.equality e)) :
    (boundary x back).matches τ back (.equality e) := by
  rw [edit.fixed side back line.1]
  exact line

theorem Clear.current (ok : Clear w z back) :
    ∀ᶠ τ in levels, ∀ (y x : SiteData),
      y.polarity = !b → boundary y back = boundary z back → Next a g τ y x →
      ∀ i : End w τ, (boundary z back).matches τ back i →
        ∃ d : Current w τ, (boundary x back).matches τ back d ∧ d.point = i.point := by
  obtain ⟨value,nz,flag⟩ := ok
  by_cases kind : (boundary z back).kind = .equality
  · filter_upwards [w.ordered,flag.equality kind] with τ data live
    obtain ⟨ctx,_⟩ := data
    intro y x side same edit i old
    obtain ⟨d,new_⟩ := live.mpr nz
    refine ⟨d,?_,(Cursor.same_point
      (Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.gp ctx.fr.dis old new_)).symm⟩
    rw [edit.fixed side back (same.symm ▸ kind),same]
    exact new_
  filter_upwards with τ
  intro y x side same edit i old
  apply edit.selected side back _ i (same.symm ▸ old)
  rw [same]
  cases i
  · exact old.1
  exact (kind old.1).elim

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
