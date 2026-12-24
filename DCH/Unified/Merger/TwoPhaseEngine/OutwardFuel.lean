module
public import DCH.Unified.Merger.TwoPhaseEngine.ForestLedger
public import DCH.Unified.Merger.TwoPhaseEngine.GuardPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreTwoPhase ColumnRay
open PerturbCmp Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {τ : Params} {c : PointCertificate S T H} {v : ColumnRay.Window}
  {l r : ColumnRay.Shot} {ls rs : List Loc} {lo hi : Line}
  {x : Data} {sd : Bool} {f h : TieBookWrapper.Heap} {L : List Point}

/-- The two sides of one physical shot charge distinct columns, even
when one side begins with the sample of a covering shortcut. -/
theorem Wing.GeneralPair.columns (pair : Wing.GeneralPair x sd τ f h c l r v ls rs lo hi)
    (cover : ∀ u ∈ v.all, u.eval τ ∈ L) :
    ls.length + rs.length ≤ openColumns L c.left.1 c.right.1 := by
  obtain ⟨_,_,_,a,b⟩ := pair.paths
  have sub : (ls ++ rs).Sublist v.all :=
    (a.1.trans ((List.filter_sublist).trans touched_sublist)).append
      (b.1.trans ((List.filter_sublist).trans touched_sublist))
  have ord : ((ls ++ rs).map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) :=
    List.pairwise_map.mpr (pair.sorted.sublist sub)
  have nd : ((ls ++ rs).map (Loc.eval τ)).Nodup := ord.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [openColumns,List.countP_eq_length_filter,←List.length_append,
    ←List.length_map (f:=Loc.eval τ)]
  apply List.Nodup.length_le_of_subset nd
  intro p m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  refine List.mem_filter.mpr ⟨cover _ (sub.subset mem),decide_eq_true ?_⟩
  rcases List.mem_append.mp mem with m|m
  · exact (charged_strict (a.1.subset m)).2
  exact (charged_strict (b.1.subset m)).2

theorem Wing.ThroughPair.columns (pair : Wing.ThroughPair x sd τ f h c l r v ls rs lo hi)
    (cover : ∀ u ∈ v.all, u.eval τ ∈ L) :
    ls.length + rs.length ≤ openColumns L c.left.1 c.right.1 := by
  obtain ⟨_,_,_,a,b⟩ := pair.paths
  have sub : (ls ++ rs).Sublist v.all :=
    (a.1.trans ((List.filter_sublist).trans touched_sublist)).append
      (b.1.trans ((List.filter_sublist).trans touched_sublist))
  have ord : ((ls ++ rs).map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) :=
    List.pairwise_map.mpr (pair.sorted.sublist sub)
  have nd : ((ls ++ rs).map (Loc.eval τ)).Nodup := ord.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [openColumns,List.countP_eq_length_filter,←List.length_append,
    ←List.length_map (f:=Loc.eval τ)]
  apply List.Nodup.length_le_of_subset nd
  intro p m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  refine List.mem_filter.mpr ⟨cover _ (sub.subset mem),decide_eq_true ?_⟩
  rcases List.mem_append.mp mem with m|m
  · exact (charged_strict (a.1.subset m)).2
  exact (charged_strict (b.1.subset m)).2

namespace Refine
variable {js : List (Job S T H)} {ys : List SiteData} {es : List (PhaseEvent S T H)}

def outward (L : List Point) (es : List (PhaseEvent S T H)) :=
  (es.map fun e => openColumns L e.low e.high).sum

def allowance (L : List Point) (j : Job S T H) :=
  openColumns L j.a.toRight.1 j.d.toLeft.1

/-- Each event in a cell consumes part of its original open interval.
The two child intervals exclude all columns charged by the pivot. -/
theorem Fits.columns {j : Job S T H} {i : ℕ} {n : i < j.state.rows.size}
    (ok : Fits j c i n) (y z : SiteData) (L : List Point) :
    allowance L (eastJob j c i n z) + allowance L (westJob j c i n y) +
      openColumns L c.left.1 c.right.1 ≤ allowance L j := by
  have left : j.a.toRight.1 ≤ c.left.1 := j.a.exits_ordered _ ok.2.1
  have right : c.right.1 ≤ j.d.toLeft.1 := (SiteEnd.selected c).exits_ordered _ ok.2.2
  have mid := c.origin_mem.1.trans c.origin_mem.2
  have := Historical.column_split L left mid
  have := Historical.column_split L (left.trans mid) right
  change openColumns L c.right.1 j.d.toLeft.1 + openColumns L j.a.toRight.1 c.left.1 +
    openColumns L c.left.1 c.right.1 ≤ openColumns L j.a.toRight.1 j.d.toLeft.1
  omega

theorem Forest.outward_le (forest : Forest W τ js ys es) (L : List Point) :
    outward L es ≤ (js.map (allowance L)).sum := by
  induction forest with
  | nil => simp [outward]
  | @cons j js vs zs F log rest valid run _ _ ih =>
    have events := (run.events valid.2.1).1
    have sum := PhaseEvent.sum_swept log L false events.ordered
    simp only [Bool.false_eq_true,↓reduceIte] at sum
    have head : outward L log ≤ allowance L j := by
      rw [outward,sum]
      apply List.countP_mono_left
      simp only [decide_eq_true_eq]
      rintro p _ ⟨e,m,_,lt,gt⟩
      exact ⟨(events.fits e m).1.trans_lt lt,gt.trans_le (events.fits e m).2⟩
    simp only [outward,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih head ⊢
    omega

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
