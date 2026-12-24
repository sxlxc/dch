module

public import DCH.Merger.ReestablishOpenShape
public import DCH.Merger.ReestablishOpenMargins
import Mathlib.Tactic

/-! Match the first-phase boundary tags to the lost or retained old
equalities. The uncut end of a slab accounts for every remaining band in
the phase-II core when its opposite end is a single open band. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T U : Finset Point} {G : Finset Shortcut} {v : SpliceView}
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G
local notation "OldEq" => EdgeEquality S V G

theorem Updated.negative_cut {l r : ℝ} {e : OldEq} (u : Updated T U G (.equality e)) (model : RoofSite S T U G l r)
    (range : e.point.1∈Icc l r) (neg : roof (UpperChain U) e.point.1<roof (UpperChain S) e.point.1) : u.reverseEnd=.cut e.point.1 := by
  cases u with
  | lost => rfl
  | equality _ z same => exact (neg.ne (same ▸ ((model.frontier_height z.facing (same ▸ range)).symm.trans z.height))).elim

theorem Historical.retag_endpoint (edit : v.Valid V T) (shrink : upperClosure T⊆upperClosure V) (e : OldEq) (z : E) (same : e.point=z.point)
    (stable : Historical.StableEnd v (.equality e)) : (Historical.Retagged edit shrink (.equality e) stable).reverseEnd=.equality z := by
  let g := Historical.retagCross edit shrink e stable
  have eq : g=z := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality g) (a₂:=.equality z) (congrArg Prod.fst same))
  exact eq ▸ rfl

namespace SiteBand

theorem Fused.follows_first {front : B} {tail : List B} {l r : ℝ} (clean : Fused U l r (front::tail)) {z : B} (mem : z∈tail) : z.leftCut=false := by
  by_contra! no
  have lo := (clean.ends z (List.mem_cons_of_mem _ mem)).1 (by simpa using no)
  cases clean.tiling with
  | cons _ _ w next => exact w.not_ge ((next.restrictions _ mem).2.1.trans_eq lo)

theorem Fused.no_right_cut {src : List B} {l r : ℝ} (clean : Fused U l r src) (sign : roof (UpperChain S) r≤roof (UpperChain U) r) (z : B) (mz : z∈src) : z.rightCut=false := by
  have ok := (clean.tiling.restrictions z mz).1
  cases z with
  | ordinary => rfl
  | reversed a b => cases b with
    | equality => rfl
    | cut y =>
      have eq : y=r := (clean.ends _ mz).2 rfl
      exact (ok.2.1.not_ge (eq ▸ sign)).elim

theorem Fused.no_left_cut {src : List B} {l r : ℝ} (clean : Fused U l r src) (sign : roof (UpperChain S) l≤roof (UpperChain U) l) (z : B) (mz : z∈src) : z.leftCut=false := by
  have ok := (clean.tiling.restrictions z mz).1
  cases z with
  | ordinary => rfl
  | reversed a b => cases a with
    | equality => rfl
    | cut x =>
      have eq : x=l := (clean.ends _ mz).1 rfl
      exact (ok.1.not_ge (eq ▸ sign)).elim

theorem Fused.left_open_core {F : List B} {lo hi x : ℝ} {f : E} (s : Fused U lo hi F) (m : .reversed (.cut x) (.equality f)∈F)
    (right : roof (UpperChain S) hi≤roof (UpperChain U) hi) : F=.reversed (.cut x) (.equality f)::F.filter (fun b => !b.fringe) := by
  obtain ⟨tail,rfl⟩ := s.left_open_shape m
  have clean : tail.filter (fun b => !b.fringe)=tail := List.filter_eq_self.mpr (fun (z : B) (mz : z∈tail) => by
    simp only [fringe,s.follows_first mz,s.no_right_cut right z (List.mem_cons_of_mem _ mz),Bool.or_self,Bool.not_false])
  change _ = .reversed (.cut x) (.equality f)::tail.filter (fun b => !b.fringe)
  rw [clean]

theorem Fused.right_open_core {F : List B} {lo hi y : ℝ} {f : E} (s : Fused U lo hi F) (m : .reversed (.equality f) (.cut y)∈F)
    (left : roof (UpperChain S) lo≤roof (UpperChain U) lo) : F=F.filter (fun b => !b.fringe)++[.reversed (.equality f) (.cut y)] := by
  obtain ⟨front,rfl⟩ := s.right_open_shape m
  have fixed := s.precedes_last rfl
  have clean : front.filter (fun b => !b.fringe)=front := List.filter_eq_self.mpr (fun (z : B) (mz : z∈front) => by
    simp only [fringe,s.no_left_cut left z (List.mem_append_left _ mz),(fixed z mz).2,Bool.or_self,Bool.not_false])
  rw [List.filter_append,clean]
  simp [fringe,leftCut,rightCut]

end SiteBand
end DCH.Merger
