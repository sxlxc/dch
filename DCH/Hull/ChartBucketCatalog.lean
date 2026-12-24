module

public import DCH.Hull.ChartBucketChunk
import Mathlib.Tactic

/-! Derive the prefix bounds of actual edit lists. The retired list uses
no activity intervals. For a new chunk the catalog supplies all arc
bounds, the physical stack supplies registration, and the separated
lookup proves ownership for the very page found by the routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Packet
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report editReal retired)
open Maintenance Kinetic BTree
open scoped Classical

variable {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ} {η : ℝ}

structure Catalog (c : Config) (epoch : Epoch) (η : ℝ) where
  state : Batch.Window c epoch [] η
  registry : ∀i,c.line i → i∈state.pool

structure Visible (w : Catalog c epoch η) (ticket : Point→ℕ) (r : Report) where
  transform : Point→Point
  ordered : r.Ordered c.tag η
  tickets : r.Tickets transform w.state.tag ticket
  member : r.real transform c.tag η∈catalogs (catalogsOf w.state.blocks w.state.parts)
  lower : r.lo.value c.tag η∈w.state.shadow.endpoints.root.forget.keys
  upper : r.hi.value c.tag η∈w.state.shadow.endpoints.root.forget.keys

def Current (c : Config) (epoch : Epoch) := ∀ᶠ η in PositiveLimit,Nonempty (Catalog c epoch η)
def Available (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (r : Report) :=
  ∀ᶠ η in PositiveLimit,∃w : Catalog c epoch η,Nonempty (Visible w ticket r)

theorem Available.current {r} (a : Available c epoch ticket r) : Current c epoch := by
  filter_upwards [a] with η v
  exact ⟨v.choose⟩

theorem Current.injective (a : Current c epoch) : Batch.Injective c := by
  obtain ⟨η,⟨w⟩⟩ := a.exists
  intro i hi j hj eq
  rw [w.state.point] at eq
  exact w.state.injective (w.registry _ hi) (w.registry _ hj) (Relabel.injective _ eq)

theorem line_registered {ids : List ℕ} {w} (stack : LineStack c q w ids) :
    ∀i∈ids,c.line i := by
  induction ids generalizing w with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨_,_,_,_,live,_,next⟩ := stack
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact live
    · exact ih next j mem

theorem arc_registered {xs} {w} (stack : ArcStack c q fb ticket w xs) :
    ∀a∈xs,c.line (ticket a.point) := by
  induction xs generalizing w with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨_,_,_,_,live,_,_,next⟩ := stack
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact live
    · exact ih next j mem

theorem retire_publication (a : Current c epoch) {ids : List ℕ} {w} (stack : LineStack c q w ids.reverse) :
    Batch.Publication c epoch (retired ids) := by
  filter_upwards [a] with η present
  obtain ⟨p⟩ := present
  refine ⟨{p.state with enrolled := ?_,good := ?_,rows := ?_}⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact p.registry i (line_registered stack _ (List.mem_reverse.mpr hi))
  · intro e he t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    contradiction
  · intro e he t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    contradiction

structure ValidEdits (p : Catalog c epoch η) (xs : Batch.Edits) : Prop where
  enrolled : ∀e∈xs.map (editReal c.tag η),e.1∈p.state.pool
  good : ∀e∈xs.map (editReal c.tag η),∀t,e.2=some t → t.Good p.state.shadow
  rows : ∀e∈xs.map (editReal c.tag η),∀t,e.2=some t →
    mentions p.state.tag (catalogs (catalogsOf p.state.blocks p.state.parts)) e.1 (projection t)

def ValidEdits.window {p : Catalog c epoch η} {xs} (v : ValidEdits p xs) :
    Batch.Window c epoch xs η := {p.state with enrolled := v.enrolled,good := v.good,rows := v.rows}

def Located (c : Config) (epoch : Epoch) (η : ℝ) (r : Report) :=
  (Maintenance.location (epoch.real c.tag η) (r.lo.value c.tag η) (r.hi.value c.tag η)).ret=
        Locate.destination c epoch r.lo r.hi

theorem located (c : Config) (epoch : Epoch) (r : Report) : ∀ᶠ η in PositiveLimit,Located c epoch η r := by
  filter_upwards [(Sentinels.Symbolic.location_real c.tag epoch r.lo r.hi).2] with η found
  exact congrArg Cslib.Algorithms.Lean.TimeM.ret found

theorem chunk_valid {r : Report} {p : Catalog c epoch η} (visible : Visible p ticket r) {w}
    (stack : ArcStack c q fb ticket w r.arcs.reverse) (found : Located c epoch η r) :
    ValidEdits p (chunkEdits c epoch ticket r) ∧ ∃u,Locate.destination c epoch r.lo r.hi=some u := by
    let v := p.state
    let report := r.real visible.transform c.tag η
    have lim := r.range_extents c.tag η visible.transform visible.ordered
    have lo : Sentinels.encode report.range.lo=r.lo.value c.tag η := by
      rw [show report.range.lo=_ from lim.1,Sentinels.Symbolic.Leaf.encode_raw]
    have hi : Sentinels.encode report.range.hi=r.hi.value c.tag η := by
      rw [show report.range.hi=_ from lim.2,Sentinels.Symbolic.Leaf.encode_raw]
    have left : Sentinels.encode report.range.lo∈v.shadow.endpoints.root.forget.keys := lo ▸ visible.lower
    have right : Sentinels.encode report.range.hi∈v.shadow.endpoints.root.forget.keys := hi ▸ visible.upper
    obtain ⟨u,loc,owner,_,_⟩ := location_ok v.shadow v.sound.tree v.sound.fields _ _
      (Sentinels.strict.monotone report.range.sorted) left right
    have matches_ : (Maintenance.location (epoch.real c.tag η) (r.lo.value c.tag η) (r.hi.value c.tag η)).ret=
        Locate.destination c epoch r.lo r.hi := found
    have at_ : Locate.destination c epoch r.lo r.hi=some u := by
      rw [←matches_,v.state,←lo,←hi]
      exact loc
    have real_ : (chunkEdits c epoch ticket r).map (editReal c.tag η)=
        Maintenance.blockEdits v.tag report.range u report.arcs := by
      rw [chunkEdits,at_,edits]
      exact (Sentinels.Symbolic.blockEdits_real _ _ _ _ _ _ _ visible.ordered visible.tickets).symm
    obtain ⟨B,_,good,_⟩ := (catalogs_spec v.blocks v.parts).1 report visible.member
    refine ⟨⟨?_,?_,?_⟩,u,at_⟩
    · intro e he
      rw [chunkEdits,at_,edits] at he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact p.registry _ (arc_registered stack a (List.mem_reverse.mpr ha))
    · intro e he t ht
      rw [real_] at he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain rfl := Option.some.inj ht
      obtain ⟨l,order,h,_⟩ := good.arcs_ok a ha
      have in_ : report.range.lo≤a.lo := (min_le_left ..).trans l
      exact ⟨Sentinels.strict.monotone in_,Sentinels.strict.monotone order.le,Sentinels.strict.monotone h,owner⟩
    · intro e he t ht
      rw [real_] at he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain rfl := Option.some.inj ht
      exact ⟨report,visible.member,a,ha,rfl,rfl⟩

theorem chunk_publication {r : Report} (a : Available c epoch ticket r) {w}
    (stack : ArcStack c q fb ticket w r.arcs.reverse) :
    Batch.Publication c epoch (chunkEdits c epoch ticket r) ∧
      ∃u,Locate.destination c epoch r.lo r.hi=some u ∧
        (chunkEdits c epoch ticket r).length=r.arcs.length := by
  have always : ∀ᶠ η in PositiveLimit,
      Nonempty (Batch.Window c epoch (chunkEdits c epoch ticket r) η) ∧
      ∃u,Locate.destination c epoch r.lo r.hi=some u := by
    filter_upwards [a,located c epoch r] with η context found
    obtain ⟨p,⟨visible⟩⟩ := context
    obtain ⟨valid,home⟩ := chunk_valid visible stack found
    exact ⟨⟨valid.window⟩,home⟩
  obtain ⟨_,_,u,eq⟩ := always.exists
  refine ⟨always.mono (fun _ h => h.1),u,eq,?_⟩
  rw [chunkEdits,eq,edits,Sentinels.Symbolic.blockEdits,List.length_map]

end DCH.Primal.Physical.ChartIndex.Buckets.Packet
