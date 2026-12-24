module

public import DCH.Hull.ChartBucketKeyPhase
import Mathlib.Tactic

/-! The final physical epoch projects to the very real transaction used
by the publication and failed-row theorems. Its newly installed catalog
can be read from the resulting canonical owners and stored intervals. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report editReal retired powers)
open Packet (Catalog)
open Maintenance Kinetic
open scoped Classical

variable {c : Config} {epoch : Epoch} {ids : List ℕ} {ticket : Point→ℕ} {η : ℝ} {rs : List Report}
variable {q : Rows 6} {fb : Row} {w x : Word}

def Plan.final (p : Plan c epoch η ids ticket rs) :=
  (transact p.hp p.old.state.decoder p.old.state.tag (degree c.exponent) p.old.state.shadow ids p.born).ret

def Plan.tested (p : Plan c epoch η ids ticket rs) :=
  Maintenance.tested p.hp p.old.state.decoder p.old.state.tag (degree c.exponent) p.old.state.shadow ids p.born

def Plan.Simple (p : Plan c epoch η ids ticket rs) :=
  (∀i∈reportHandles p.old.state.tag p.frame,i∉reportHandles p.old.state.tag p.born) ∧
    (reportHandles p.old.state.tag p.born).Nodup

def Plan.Published (p : Plan c epoch η ids ticket rs) :=
  ∃A,Sound p.hp p.old.state.decoder (degree c.exponent) A p.final ∧ p.final.Within p.old.state.pool ∧
    Maintenance.Published p.final A p.old.state.tag (p.frame++p.born)

theorem Input.arcs (stack : Input c q fb ticket w rs) (r : Report) (hr : r∈rs) :
    ∀a∈r.arcs,c.line (ticket a.point) := by
  induction rs generalizing w with
  | nil => contradiction
  | cons x rs ih =>
    obtain ⟨i,row,_,_,_,arcs,tail⟩ := stack
    rcases List.mem_cons.mp hr with rfl | mem
    · exact fun a ha => Packet.arc_registered arcs a (List.mem_reverse.mpr ha)
    · exact ih tail mem

theorem Plan.published_final (p : Plan c epoch η ids ticket rs) (large : 256≤c.exponent)
    (simple : p.Simple) (gone : Packet.LineStack c q x ids.reverse)
    (born : Input c q fb ticket w rs) : p.Published := by
  let v := p.old.state
  have reg (i) (hi : i∈reportHandles v.tag p.gone) : i∈v.pool := by
    have present : i∈ids := p.drop ▸ hi
    exact p.old.registry _ (Packet.line_registered gone i (List.mem_reverse.mpr present))
  have new_ (r) (hr : r∈p.born) (a) (ha : a∈r.arcs) : v.tag a.point∈v.pool := by
    obtain ⟨r,on_,rfl⟩ := List.mem_map.mp hr
    change a∈r.arcs.map (Sentinels.Symbolic.Arc.real p.transform c.tag η) at ha
    obtain ⟨line,hl,rfl⟩ := List.mem_map.mp ha
    change p.old.state.tag (p.transform line.point)∈v.pool
    rw [p.labels r on_ line hl]
    exact p.old.registry _ (born.arcs _ on_ _ hl)
  have geo (r) (hr : r∈p.born) : ∃B,r.Good B := by
    obtain ⟨B,_,good,_⟩ := (catalogs_spec p.blocks p.parts).1 r (p.now _ (List.mem_append_right _ hr))
    exact ⟨B,good⟩
  have kept (i) (hi : i∈reportHandles v.tag p.frame) : i∉reportHandles v.tag p.gone := by
    rw [←show ids=reportHandles v.tag p.gone from p.drop];exact p.apart i hi
  have out := transact_published (epoch_parameters large).1 p.hp v.decoder v.tag v.shadow v.sound
    v.pool v.scope v.injective p.frame p.gone p.born p.published kept simple.1
    (reports_consistent simple.2) reg new_ geo
  rw [←show ids=reportHandles v.tag p.gone from p.drop] at out
  exact out

def actual (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :=
  (Sentinels.Symbolic.transact baseHeap.toVerticalHeap c.point (powers c.tag) ticket
    (degree c.exponent) epoch ids rs).ret.data

theorem actual_eq (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    Batch.result c (inserted c epoch rs) (commands c (inserted c epoch rs) ids ticket rs)=
      actual c epoch ids ticket rs := output_eq ..

theorem final_real (large : 256≤c.exponent) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀p : Plan c epoch η ids ticket rs,
      (actual c epoch ids ticket rs).real c.tag η=Relabel.mutable p.old.state.order p.final ∧
      Batch.failures c (removed c (inserted c epoch rs) ids)
        (schedule c (removed c (inserted c epoch rs) ids) ticket rs)=p.tested := by
  let mid := inserted c epoch rs
  let xs := commands c mid ids ticket rs
  filter_upwards [aligned c epoch ids ticket rs,schedule_real c mid ids ticket rs,failed c mid ids ticket rs,
    (Sentinels.Symbolic.writeAll_real baseHeap.toVerticalHeap c.point c.tag mid xs).2] with η eq rows bad run
  intro p
  let patch := p.patch large (eq p)
  have same : (Maintenance.writeAll baseHeap.toVerticalHeap c.point (mid.real c.tag η)
      (xs.map (editReal c.tag η))).ret=(Batch.result c mid xs).real c.tag η :=
    congrArg Cslib.Algorithms.Lean.TimeM.ret run
  have data : (xs.map (editReal c.tag η))=retiredRows ids++
      p.born.flatMap (resolve p.stage p.old.state.tag) := by
    rw [show xs=retired ids++schedule c (removed c mid ids) ticket rs from rfl,List.map_append,
      Sentinels.Symbolic.retired_real,rows patch]
    rfl
  rw [data,show mid.real c.tag η=_ from eq p,p.old.state.point,(Relabel.writes_projects _ _ _ _ _).1] at same
  refine ⟨?_,bad patch⟩
  rw [←actual_eq,Plan.final,transact_run]
  exact same.symm

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
