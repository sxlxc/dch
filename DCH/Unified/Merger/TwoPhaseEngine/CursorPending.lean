module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorReuse
public import DCH.Unified.Merger.TwoPhaseEngine.SplitPending
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {i j : SiteEnd S V L} {state : PayloadState S}
  {x : Data} {sd : Bool} {z : SiteData}

theorem inner_neighbors {v : Loc} {lane : List Loc}
    (chain : ChainAt lane τ S) (mem : v ∈ lane)
    (span : InnerSpan (UpperChain S) (v.eval τ).1) :
    ∃ a d, ShadowNeighbors lane v (some a) (some d) := by
  rw [←chain.order] at span
  obtain ⟨⟨p,mp,lp⟩,q,mq,rq⟩ := span
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mp
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp mq
  have ord := upperChain_increasing S
  rw [←chain.order,List.pairwise_map] at ord
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp md
  have low : j < i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (lp.asymm (List.pairwise_iff_getElem.mp ord i j hi hj lt)).elim
    · exact (lt_irrefl _ lp).elim
    exact gt
  have high : i < k := by
    rcases lt_trichotomy k i with lt|rfl|gt
    · exact (rq.asymm (List.pairwise_iff_getElem.mp ord k i hk hi lt)).elim
    · exact (lt_irrefl _ rq).elim
    exact gt
  refine ⟨lane[i+1]'(by omega),lane[i-1]'(by omega),i,hi,rfl,List.getElem?_eq_getElem _,?_⟩
  rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left hi.le,List.getElem?_take_of_lt (by omega)]
  exact List.getElem?_eq_getElem _

open Refine

theorem pending_iff (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) L)
    (low : z.lo.matches τ false i) (high : z.hi.matches τ true j)
    (ord : i.Ordered j) (rows : SliceRows i.point j.point state.rows)
    (points : z.inner.map (Loc.eval τ) = state.rows.items.map SiteInput.p)
    (roof : RoofSite S T (discretize T H) H i.point.1 j.point.1)
    (dom : ∀ x ∈ Set.Icc i.point.1 j.point.1, InnerSpan (UpperChain S) x)
    (plain : z.owner = none) (side : z.polarity = sd)
    (chain : ChainAt (x.lane sd) τ S) (inner : z.inner.Sublist (x.lane sd))
    (u : Updated T (discretize T H) H i) (v : Updated T (discretize T H) H j) :
    (z.keys = Candidate.keys z.inner ∧ Reusable τ false z.lo u ∧ Reusable τ true z.hi v) ↔
      ∃ job : Job S T H, job.z = z ∧ Pending x sd τ job ∧
        RoofSite S T (discretize T H) H job.a.point.1 job.d.point.1 ∧
        job.a.point = i.point ∧ job.d.point = j.point := by
  rw [reusable_iff oldGP oldDis gp dis low u,reusable_iff oldGP oldDis gp dis high v]
  constructor
  · rintro ⟨keys,⟨a,nowA⟩,d,nowD⟩
    have lo := same_column oldGP oldDis gp dis low nowA
    have hi := same_column oldGP oldDis gp dis high nowD
    have left := same_point lo
    have right := same_point hi
    have nbr (w) (m : w ∈ z.inner) : ∃ a d, ShadowNeighbors (x.lane sd) w (some a) (some d) := by
      have hit := List.mem_map_of_mem (f:=Loc.eval τ) m
      rw [points,rows.points,closedPart,List.mem_filter,decide_eq_true_eq] at hit
      exact inner_neighbors chain (inner.subset m) (dom _ hit.2)
    rw [left,right] at rows roof
    exact ⟨⟨z,a,d,.fresh state.rows⟩,rfl,
      ⟨changed_order shrink ord lo hi,rows,rfl,nowA,nowD,points,keys,plain,side,inner,nbr⟩,
      roof,left.symm,right.symm⟩
  rintro ⟨job,rfl,pre,_⟩
  exact ⟨pre.keys,⟨_,pre.low⟩,_,pre.high⟩

theorem inverted_no_pending (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (low : z.lo.matches τ false i) (high : z.hi.matches τ true j)
    (u : Updated T (discretize T H) H i) (v : Updated T (discretize T H) H j)
    (lost : u.current.inversions ≠ 0 ∨ v.current.inversions ≠ 0) :
    ¬ ∃ job : Job S T H, job.z = z ∧ Pending x sd τ job := by
  rintro ⟨job,rfl,pre⟩
  exact lost_job oldGP oldDis gp dis low high u v lost ⟨job,rfl,pre.low,pre.high⟩

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
