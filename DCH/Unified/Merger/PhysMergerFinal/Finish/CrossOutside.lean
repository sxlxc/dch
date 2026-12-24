module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.NoOld
import Mathlib.Tactic

/-! Old ordinary bands stay ordinary near any contact strictly outside the splice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Start
open Start.Reverse (Entry Sheet Links Fits EventAt)
open Start.Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


open Start.Ticket Set
namespace CrossingRange
variable {S V T U W : Finset Point} {H : Finset Shortcut} {l r : ℝ}
  {bs : List (SiteBand S T H)} {z : Point} {view : SpliceView}

theorem normal (geom : Second.Geometry S T U H l r)
    (tile : SiteBand.Tiling U l r bs) (good : ∀ a ∈ bs, Plain a)
    (hulls : z ∈ upperHull S ∩ upperHull T)
    (none : ¬ ∃ e : Bool × EdgeEquality S T H, e ∈ bs.reverse.flatMap ends ∧ e.2.point = z)
    (a : SiteBand S T H) (m : a ∈ bs) (here : z.1 ∈ Icc a.lo a.hi) :
    ∀ x ∈ Icc a.lo a.hi, roof (UpperChain S) x ≤ roof (UpperChain U) x := by
    obtain ⟨sound,low,mid,high⟩ := tile.restrictions a m
    cases a with
    | ordinary b =>
      cases b with
      | normal => exact sound.2
      | inverted => exact (good _ m).elim
    | reversed x y =>
      exfalso
      let a : SiteBand S T H := .reversed x y
      have one : SiteBand.Tiling U a.lo a.hi [a] := .cons a sound mid (.nil _)
      obtain ⟨f,hf,eq⟩ := (one.exact_equalities (geom.roofSite.restrict low high)
        mid geom.cuts geom.gp geom.dis (fun _ h => geom.spans _ (Icc_subset_Icc low high h)) here).mpr hulls
      rw [List.flatMap_singleton] at hf
      have mark (z : ReverseEnd S T H) (dir : Bool) (mem : f ∈ z.handles) : (dir,f) ∈ endAt dir z := by
        cases z
        · exact List.mem_singleton.mpr (congrArg (Prod.mk dir) (List.mem_singleton.mp mem))
        contradiction
      rcases List.mem_append.mp hf with h|h
      · exact none ⟨(true,f),List.mem_flatMap.mpr ⟨_,List.mem_reverse.mpr m,
          List.mem_append_right _ (mark _ _ h)⟩,eq⟩
      exact none ⟨(false,f),List.mem_flatMap.mpr ⟨_,List.mem_reverse.mpr m,
        List.mem_append_left _ (mark _ _ h)⟩,eq⟩

theorem stays (edit : view.Valid V T)
    (old : RoofSite S V U H l r) (fresh : RoofSite S T W H l r)
    {x : ℝ} (m : x ∈ Icc l r) (off : view.Outside x)
    (above : roof (UpperChain S) x ≤ roof (UpperChain U) x) :
    roof (UpperChain S) x ≤ roof (UpperChain W) x := by
  have sp := old.outerSpan _ m
  let p : Point := (x,roof (UpperChain S) x)
  have h : p ∈ upperClosure U := closure_iff_roof.mpr
    ⟨⟨let ⟨u,k,h⟩ := sp.1; ⟨u,k,h.le⟩,let ⟨u,k,h⟩ := sp.2; ⟨u,k,h.le⟩⟩,above⟩
  rw [old.clipped] at h
  have n : p ∈ upperClosure W := by
    rw [fresh.clipped]
    exact (edit.outside_clipped H (p:=p) off).1.mp h
  exact (closure_iff_roof.mp n).2

theorem near_west {x y : ℝ} (off : view.Outside y) (lt : x < y) :
    ∃ u ∈ Ioo x y, view.Outside u := by
  rcases off with ⟨v,m,p⟩ | ⟨v,m,p⟩
  · obtain ⟨u,a,b⟩ := exists_between lt
    exact ⟨u,⟨a,b⟩,.inl ⟨_,m,b.trans p⟩⟩
  obtain ⟨u,a,b⟩ := exists_between (max_lt lt p)
  exact ⟨u,⟨(max_lt_iff.mp a).1,b⟩,.inr ⟨_,m,(max_lt_iff.mp a).2⟩⟩

theorem near_east {x y : ℝ} (off : view.Outside x) (lt : x < y) :
    ∃ u ∈ Ioo x y, view.Outside u := by
  rcases off with ⟨v,m,p⟩ | ⟨v,m,p⟩
  · obtain ⟨u,a,b⟩ := exists_between (lt_min lt p)
    exact ⟨u,⟨a,(lt_min_iff.mp b).1⟩,.inl ⟨_,m,(lt_min_iff.mp b).2⟩⟩
  obtain ⟨u,a,b⟩ := exists_between lt
  exact ⟨u,⟨a,b⟩,.inr ⟨_,m,p.trans a⟩⟩

end CrossingRange
end DCH.Unified.Merger.PhysMergerFinal.Finish
