module

public import DCH.Merger.InitialNeighbors
import Mathlib.Tactic

/-! Each pair of consecutive crossings corresponds to one and only
one of the two ordered output tapes. The finite minimum here proves
completeness of the merge. The implementation reads the two heads. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

def Below (S T : Finset Point) (l h : ℝ) : Prop :=
  ∀ z ∈ Ioo l h,roof (UpperChain S) z<roof (UpperChain T) z

theorem below_of_band (geo : Geometry S T G K)
    (mem : (l,h)∈realBands (UpperChain S) (UpperChain T)) :
    l<h ∧ Below S T l h := by
  obtain ⟨a,b,_,width,low,eq⟩ := (realBands_spec geo.gp geo.dis _).mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨width,low⟩

theorem band_of_below (w : Strip e f x y) (low : Below S T e.point.1 f.point.1) :
    (e.point.1,f.point.1)∈realBands (UpperChain S) (UpperChain T) := by
  have lo := (gate_iff w (z:=e.point.1) ⟨le_rfl,w.width.le⟩).mpr (common w e ⟨le_rfl,w.width.le⟩)
  have hi := (gate_iff w (z:=f.point.1) ⟨w.width.le,le_rfl⟩).mpr (common w f ⟨w.width.le,le_rfl⟩)
  obtain ⟨a,b,pair,ea,fb⟩ := neighboring (gates_order w.gp w.dis) w.width lo hi
    (fun z m g => (low z m).ne ((gate_iff w (Ioo_subset_Icc_self m)).mp g))
  refine (realBands_spec w.gp w.dis _).mpr ⟨a,b,pair,by rw [ea,fb]; exact w.width,?_,by rw [ea,fb]⟩
  unfold BetweenRoofs
  rw [ea,fb]
  exact low

theorem polarity
    (diff : ∀z∈Ioo l h,roof (UpperChain S) z≠roof (UpperChain T) z) :
    Below S T l h ∨ Below T S l h := by
  by_contra! neg
  unfold Below at neg
  push Not at neg
  obtain ⟨⟨u,mu,hu⟩,v,mv,hv⟩ := neg
  have meet : ∃ z∈Ioo l h,roof (UpperChain S) z=roof (UpperChain T) z := by
    rcases le_total u v with le|le
    · obtain ⟨q,m,ha,hb⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) le (.inr ⟨hu,hv⟩)
      exact ⟨q.1,⟨mu.1.trans_le m.1,m.2.trans_lt mv.2⟩,ha.symm.trans hb⟩
    · obtain ⟨q,m,ha,hb⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) le (.inl ⟨hv,hu⟩)
      exact ⟨q.1,⟨mv.1.trans_le m.1,m.2.trans_lt mu.2⟩,ha.symm.trans hb⟩
  exact meet.elim fun z m => diff _ m.1 m.2

theorem nextBand (w : Strip e f x y) :
    ∃ (i : X) (j : Y),Strip e i x j ∧ i.point.1≤f.point.1 ∧
      ((e.point.1,i.point.1)∈realBands (UpperChain S) (UpperChain T) ∨
       (x.point.1,j.point.1)∈realBands (UpperChain T) (UpperChain S)) := by
  obtain ⟨a,ma,eq⟩ := (gate_iff w (z:=f.point.1) ⟨w.width.le,le_rfl⟩).mpr (common w f ⟨w.width.le,le_rfl⟩)
  let tail := (gateList S T).toFinset.filter (fun b => e.point.1<b.point.1)
  have mem : a∈tail := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ma,by rw [eq]; exact w.width⟩
  obtain ⟨b,mb,least⟩ := tail.exists_min_image (fun v => v.point.1) ⟨a,mem⟩
  obtain ⟨bp,lt⟩ := Finset.mem_filter.mp mb
  obtain ⟨i,at_⟩ := gate_edge w.toGeometry (z:=b.point.1) ⟨b,List.mem_toFinset.mp bp,rfl⟩
  have width : e.point.1< i.point.1 := by rwa [at_]
  have end_ : i.point.1≤f.point.1 := at_.le.trans ((least _ mem).trans_eq eq)
  obtain ⟨j,same⟩ := w.toGeometry.cross w.lo w.hi i ⟨width.le,end_⟩
  have block : Strip e i x j := ⟨w.toGeometry,w.lo,same,width⟩
  refine ⟨i,j,block,end_,?_⟩
  have diff (v) (hv : v∈Ioo e.point.1 i.point.1) :
      roof (UpperChain S) v≠roof (UpperChain T) v := by
    intro val
    obtain ⟨c,mc,cc⟩ := (gate_iff block (Ioo_subset_Icc_self hv)).mpr val
    exact hv.2.not_ge (at_.le.trans ((least c (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr mc,by rw [cc]; exact hv.1⟩)).trans_eq cc))
  rcases polarity diff with front|back
  · exact .inl (band_of_below block front)
  · exact .inr (band_of_below block.flip (by rw [w.lo,same]; exact back))

end Seeding

end DCH.Merger
