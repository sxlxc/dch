module

public import DCH.Hull.ChartBucketContinue
import Mathlib.Tactic

/-! Switch catalogs at the end of the retirement phase. The only
publication hypothesis here is the old table at entry. Its frame
survives the exact list of retirements, and the incoming geometry
provides the catalog for every subsequent prefix. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report editReal retired writeAll_real)
open Batch (Edits)
open Packet (Catalog Visible Current)
open Maintenance Kinetic
open scoped Classical

variable {c : Config} {epoch : Epoch} {ids : List ℕ} {ticket : Point→ℕ} {η : ℝ}
variable {q : Rows 6} {w : Word} {rs : List Report}

def removed (c : Config) (epoch : Epoch) (ids : List ℕ) :=
  Batch.result c epoch (retired ids)

structure Patch (c : Config) (epoch : Epoch) (η : ℝ) (ids : List ℕ)
    (ticket : Point→ℕ) (rs : List Report) where
  prior : Catalog c epoch η
  frame : List Maintenance.Payload
  gone : List Maintenance.Payload
  drop : ids=reportHandles prior.state.tag gone
  published : Published prior.state.shadow prior.state.activity prior.state.tag (frame++gone)
  apart : ∀i∈reportHandles prior.state.tag frame,i∉ids
  blocks : Finset (Finset Point)
  parts : ∀B,Maintained.Partition B (chunkSize c.exponent)
  few : blocks.card≤blockCap c.exponent
  ticketed : ∀p∈blocks.biUnion id,prior.state.decoder (prior.state.tag p)=p
  transform : Point→Point
  now : ∀r∈frame++rs.map (Report.real transform c.tag η),r∈catalogs (catalogsOf blocks parts)
  ordered : ∀r∈rs,r.Ordered c.tag η
  labels : ∀r∈rs,r.Tickets transform prior.state.tag ticket
  present : ∀r∈rs,r.lo.value c.tag η∈prior.state.shadow.endpoints.root.forget.keys ∧
    r.hi.value c.tag η∈prior.state.shadow.endpoints.root.forget.keys

def Change (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :=
  ∀ᶠ η in PositiveLimit,Nonempty (Patch c epoch η ids ticket rs)

theorem Change.current (ok : Change c epoch ids ticket rs) : Current c epoch :=
  ok.mono fun _ h => ⟨h.some.prior⟩

def Patch.hp (p : Patch c epoch η ids ticket rs) := Relabel.both baseHeap.toVerticalHeap p.prior.state.order
def Patch.clean (p : Patch c epoch η ids ticket rs) :=
  (Maintenance.writeAll p.hp p.prior.state.decoder p.prior.state.shadow (retiredRows ids)).ret
def Patch.failed (p : Patch c epoch η ids ticket rs) :=
  failedRows p.hp p.prior.state.decoder p.clean
    ((rs.map (Report.real p.transform c.tag η)).flatMap (resolve p.prior.state.shadow p.prior.state.tag))

theorem projected_clean (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀p : Patch c epoch η ids ticket rs,
      (removed c epoch ids).real c.tag η=Relabel.mutable p.prior.state.order p.clean := by
  filter_upwards [(writeAll_real baseHeap.toVerticalHeap c.point c.tag epoch (retired ids)).2] with η equal
  intro p
  have eq : (Maintenance.writeAll baseHeap.toVerticalHeap c.point (epoch.real c.tag η)
      ((retired ids).map (editReal c.tag η))).ret=(removed c epoch ids).real c.tag η :=
    congrArg Cslib.Algorithms.Lean.TimeM.ret equal
  rw [Sentinels.Symbolic.retired_real,p.prior.state.state,p.prior.state.point,
    (Relabel.writes_projects _ _ _ _ _).1] at eq
  exact eq.symm

theorem Change.next (ok : Change c epoch ids ticket rs) (stack : Packet.LineStack c q w ids.reverse) :
    Available c (removed c epoch ids) ticket rs := by
  filter_upwards [ok,projected_clean c epoch ids ticket rs] with η patch aligned
  obtain ⟨p⟩ := patch
  let v := p.prior.state
  have reg (i) (hi : i∈ids) : i∈v.pool := p.prior.registry i
    (Packet.line_registered stack _ (List.mem_reverse.mpr hi))
  have pub : Published p.clean (afterActivity v.activity (retiredRows ids)) v.tag p.frame := by
    have free (i) (hi : i∈reportHandles v.tag p.frame) : i∉reportHandles v.tag p.gone := by
      rw [←show ids=reportHandles v.tag p.gone from p.drop]
      exact p.apart i hi
    have ready := cleared p.hp v.decoder v.tag v.shadow v.sound v.pool v.scope v.injective
      p.frame p.gone p.published free (by rw [←show ids=reportHandles v.tag p.gone from p.drop];exact reg)
    rw [←show ids=reportHandles v.tag p.gone from p.drop] at ready
    exact ready
  have state := writeAll_sound p.hp v.decoder v.shadow v.sound v.pool v.scope v.injective (retiredRows ids)
    (by intro e he;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he;exact reg i hi)
    (by intro e he t ht;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he;contradiction)
  have keys : p.clean.endpoints=v.shadow.endpoints := state.2.2.1
  have sub : SubPublished p.clean (afterActivity v.activity (retiredRows ids)) v.tag
      (catalogs (catalogsOf p.blocks p.parts)) := by
    intro i row rd
    obtain ⟨r,hr,a,ha,idx,geo⟩ := (pub i row).mp rd
    exact ⟨r,p.now _ (List.mem_append_left _ hr),a,ha,idx,geo⟩
  let result : Batch.Window c (removed c epoch ids) [] η :=
    ⟨v.order,p.clean,v.decoder,v.tag,aligned p,v.point,afterActivity v.activity (retiredRows ids),state.1,
      by rw [keys];exact v.domain,p.blocks,p.parts,p.few,p.ticketed,sub,v.pool,state.2.1,v.injective,
      by simp,by simp,by simp⟩
  let next : Catalog c (removed c epoch ids) η := ⟨result,p.prior.registry⟩
  refine ⟨next,?_⟩
  intro r hr
  have same : next.state.shadow.endpoints=v.shadow.endpoints := keys
  exact ⟨p.transform,p.ordered r hr,p.labels r hr,p.now _ (List.mem_append_right _ (List.mem_map_of_mem hr)),
    by rw [same];exact (p.present r hr).1,by rw [same];exact (p.present r hr).2⟩

theorem schedule_real (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀p : Patch c epoch η ids ticket rs,
      (schedule c (removed c epoch ids) ticket rs).map (editReal c.tag η)=
        (rs.map (Report.real p.transform c.tag η)).flatMap (resolve p.prior.state.shadow p.prior.state.tag) := by
  filter_upwards [located c epoch rs] with η found
  intro p
  rw [removed,schedule_after,schedule,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  let v := p.prior.state
  let report := r.real p.transform c.tag η
  have lim := r.range_extents c.tag η p.transform (p.ordered r hr)
  have lo : Sentinels.encode report.range.lo=r.lo.value c.tag η := by
    rw [show report.range.lo=_ from lim.1,Sentinels.Symbolic.Leaf.encode_raw]
  have hi : Sentinels.encode report.range.hi=r.hi.value c.tag η := by
    rw [show report.range.hi=_ from lim.2,Sentinels.Symbolic.Leaf.encode_raw]
  have match_ := found r hr
  unfold Packet.Located at match_
  rw [v.state,←lo,←hi] at match_
  change (Packet.chunkEdits c epoch ticket r).map _=resolve v.shadow v.tag report
  rw [Packet.chunkEdits,resolve,show (Maintenance.location v.shadow (Sentinels.encode report.range.lo)
    (Sentinels.encode report.range.hi)).ret=_ from match_]
  cases Locate.destination c epoch r.lo r.hi with
  | none => rfl
  | some u =>
    exact (Sentinels.Symbolic.blockEdits_real _ _ _ _ _ _ _ (p.ordered r hr) (p.labels r hr)).symm

theorem failed (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀p : Patch c epoch η ids ticket rs,
      Batch.failures c (removed c epoch ids) (schedule c (removed c epoch ids) ticket rs)=p.failed := by
  filter_upwards [Batch.failures_real c (removed c epoch ids) (schedule c (removed c epoch ids) ticket rs),
    projected_clean c epoch ids ticket rs,schedule_real c epoch ids ticket rs] with η actual clean rows
  intro p
  rw [actual,clean p,rows p,p.prior.state.point,Batch.failures_project]
  rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
