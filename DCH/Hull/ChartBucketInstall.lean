module

public import DCH.Hull.ChartBucketActual
import Mathlib.Tactic

/-! End-to-end retire and install on the native chart after the endpoint
pass of a transaction. The logical hypotheses concern the pre-insertion
catalogs. The physical argument lists contain no precomputed page names,
owner choices, failure flags, or shared chunk records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report)
open Batch (atExtra Extras)
open Maintenance
open scoped Classical

local notation "comparisonCost" => Sentinels.Symbolic.RecordKeys.NavigationCompare.clock

def Legal (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :=
  ∀ᶠ η in PositiveLimit,∃p : Plan c epoch η ids ticket rs,p.Simple

variable {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ}
variable {m : Fleet} {ids : List ℕ} {rs : List Report}

theorem Legal.post (ok : Legal c epoch ids ticket rs) (large : 256≤c.exponent) :
    Capacity c (inserted c epoch rs) ∧ Change c (inserted c epoch rs) ids ticket rs := by
  have all_ := aligned c epoch ids ticket rs
  constructor
  · filter_upwards [ok,all_] with η plan match_
    exact plan.choose.cap large (match_ _)
  · filter_upwards [ok,all_] with η plan match_
    exact ⟨plan.choose.patch large (match_ _)⟩

theorem handles (v : Point→Point) (tag getId : Point→ℕ) (η : ℝ) (rs : List Report) :
    (reportHandles getId (rs.map (Report.real v tag η))).length=count rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (((r.real v tag η).arcs.map (getId ∘ IntervalTree.Arc.point))++reportHandles getId (rs.map (Report.real v tag η))).length=_
    rw [List.length_append,List.length_map,ih]
    simp [count,Report.real]

structure Installed (N : ℕ) (c : Config) (epoch : Epoch) (q : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (s t : Mem) (m b : Fleet)
    (e : Extras) (k : ℕ) : Prop where
  completed : Completed N c (inserted c epoch rs) q fb ids ticket rs s t m b e k
  state : Archive (atExtra c e) t.heap b (actual c epoch ids ticket rs) q fb
  layer : Layer mutableBase c.exponent (actual c epoch ids ticket rs) c.tag (Arena.project t.heap) c.root
  physical : c.space t.heap b≤c.space s.heap m+7*(ids.length+count rs)
  shadow : ∀ᶠ η in PositiveLimit,∀p : Plan c epoch η ids ticket rs,p.Simple →
    (actual c epoch ids ticket rs).real c.tag η=Relabel.mutable p.old.state.order p.final ∧
    p.Published ∧
    k+c.potential b (actual c epoch ids ticket rs) ≤ c.potential m (inserted c epoch rs)+
      (cost N c.exponent rs.length (ids.length+(reportHandles p.old.state.tag p.born).length)
        p.tested.length+49)

/-- The entire write phase, starting immediately after key insertion
and any split handling. The root, hierarchy and both raw input lists
are in registers on entry. Registers for the shared header, publication
packet and sweep are set by the program itself. -/
theorem install_runs (large : 256≤c.exponent) (s : Mem)
    (old : Archive c s.heap m (inserted c epoch rs) q fb)
    (stable : Stable c s.heap m (inserted c epoch rs) fb (s.reg (high 2))) (root : s.reg (high 1)=c.root)
    (gone : Packet.LineStack c q (oldLines s) ids.reverse)
    (born : Input c q fb ticket (s.reg (high 0)) rs) (logical : Legal c epoch ids ticket rs) :
    ∃t b e k,transaction.Runs s t k (maximum c s.heap m ids rs) ∧
      Installed comparisonCost c epoch q fb ids ticket rs s t m b e k := by
  obtain ⟨cap,ok⟩ := logical.post large
  obtain ⟨t,b,e,k,run,done⟩ := transaction_runs rfl large cap s old stable root gone born ok
  refine ⟨t,b,e,k,run,done,done.archive,done.archive.index.layer,done.space,?_⟩
  filter_upwards [final_real large epoch ids ticket rs] with η projection
  intro p simple
  obtain ⟨aligned,match_⟩ := projection p
  refine ⟨aligned,p.published_final large simple gone born,?_⟩
  have paid := done.paid
  rw [match_] at paid
  unfold bill at paid
  rw [show output c (inserted c epoch rs) ids ticket rs=actual c epoch ids ticket rs from rfl] at paid
  rw [Plan.born,handles]
  exact paid

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
