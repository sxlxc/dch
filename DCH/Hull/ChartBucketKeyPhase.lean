module

public import DCH.Hull.ChartBucketTransaction
import Mathlib.Tactic

/-! Obtain all logical preconditions of the publication routine from
the state before the symbolic endpoint insertion pass. No postulated
ownership, membership after splitting, or post-insertion prefix bounds
are needed. The native entry state still has to implement that pass. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report retired powers endpoints)
open Batch (Edits atExtra Extras)
open Packet (Catalog)
open Maintenance Kinetic BTree
open scoped Classical

theorem keys_track {H : Type} {D : ℕ→ℕ} {g A} (hg : 2≤g) (hp : VerticalHeap H D)
    (point : ℕ→Point) (s : Maintenance.Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (scope : s.Within pool) (past xs : List ℝ)
    (track : s.endpoints=(Addressed.run g past).ret) :
    (keys hp g point s xs).ret.endpoints=(Addressed.run g (xs.reverse++past)).ret := by
  induction xs generalizing s past with
  | nil => exact track
  | cons x xs ih =>
    have step := Addressed.putExtent_ok hg x s.endpoints v.tree s.extents v.fields
    have next : (insertKey hp g point s x).ret.endpoints=(Addressed.run g (x::past)).ret := by
      change (Addressed.putExtent g x s.endpoints s.extents).ret.1.1=_
      rw [step.1]
      rw [track];rfl
    obtain ⟨ready,in_,_⟩ := insertKey_sound hg hp point s v pool scope x
    rw [List.reverse_cons,List.append_assoc];exact ih _ ready in_ _ next

def inserted (c : Config) (epoch : Epoch) (rs : List Report) :=
  (Sentinels.Symbolic.keys baseHeap.toVerticalHeap c.point (powers c.tag) (degree c.exponent)
    epoch (endpoints rs)).ret.data

structure Plan (c : Config) (epoch : Epoch) (η : ℝ) (ids : List ℕ)
    (ticket : Point→ℕ) (rs : List Report) where
  old : Catalog c epoch η
  frame : List Maintenance.Payload
  gone : List Maintenance.Payload
  drop : ids=reportHandles old.state.tag gone
  published : Published old.state.shadow old.state.activity old.state.tag (frame++gone)
  apart : ∀i∈reportHandles old.state.tag frame,i∉ids
  blocks : Finset (Finset Point)
  parts : ∀B,Maintained.Partition B (chunkSize c.exponent)
  few : blocks.card≤blockCap c.exponent
  ticketed : ∀p∈blocks.biUnion id,old.state.decoder (old.state.tag p)=p
  transform : Point→Point
  now : ∀r∈frame++rs.map (Report.real transform c.tag η),r∈catalogs (catalogsOf blocks parts)
  ordered : ∀r∈rs,r.Ordered c.tag η
  labels : ∀r∈rs,r.Tickets transform old.state.tag ticket
  past : List ℝ
  track : old.state.shadow.endpoints=(Addressed.run (degree c.exponent) past).ret
  room : past.length+(endpoints rs).length≤2^(c.exponent+6)

variable {c : Config} {epoch : Epoch} {ids : List ℕ} {ticket : Point→ℕ} {η : ℝ} {rs : List Report}

def Plan.hp (p : Plan c epoch η ids ticket rs) := Relabel.both baseHeap.toVerticalHeap p.old.state.order
def Plan.born (p : Plan c epoch η ids ticket rs) := rs.map (Report.real p.transform c.tag η)
def Plan.stage (p : Plan c epoch η ids ticket rs) :=
  (keys p.hp (degree c.exponent) p.old.state.decoder p.old.state.shadow (endpointStream p.born)).ret
def Plan.aligned (p : Plan c epoch η ids ticket rs) :=
  (inserted c epoch rs).real c.tag η=Relabel.mutable p.old.state.order p.stage

theorem aligned (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) :
    ∀ᶠ η in PositiveLimit,∀p : Plan c epoch η ids ticket rs,p.aligned := by
  filter_upwards [(Sentinels.Symbolic.keys_real baseHeap.toVerticalHeap c.point c.tag (degree c.exponent)
    epoch (endpoints rs)).2] with η equal
  intro p
  have eq : (keys baseHeap.toVerticalHeap (degree c.exponent) c.point (epoch.real c.tag η)
      ((endpoints rs).map (fun x => x.value c.tag η))).ret=(inserted c epoch rs).real c.tag η :=
    congrArg Cslib.Algorithms.Lean.TimeM.ret equal
  rw [←Sentinels.Symbolic.endpoints_real _ _ p.transform _ p.ordered,p.old.state.state,p.old.state.point,
    (Relabel.keys_projects _ _ _ _ _ _).1] at eq
  exact eq.symm

theorem Plan.cap (p : Plan c epoch η ids ticket rs) (large : 256≤c.exponent) (eq : p.aligned) :
    ((inserted c epoch rs).real c.tag η).endpoints.root.forget.keys.length≤2^(c.exponent+6) := by
  let v := p.old.state
  have hg := (epoch_parameters large).1
  have tracked := keys_track hg p.hp v.decoder v.shadow v.sound v.pool v.scope p.past
    (endpointStream p.born) p.track
  rw [show (inserted c epoch rs).real c.tag η=_ from eq]
  change p.stage.endpoints.root.forget.keys.length≤_
  rw [stage,tracked,(Addressed.run_ok hg _).2]
  apply (Cached.Root.run_size hg _).trans
  rw [List.length_append,List.length_reverse,born,Sentinels.Symbolic.endpoints_real _ _ _ _ p.ordered,
    List.length_map,Nat.add_comm]
  exact p.room

def Plan.patch (p : Plan c epoch η ids ticket rs) (large : 256≤c.exponent) (eq : p.aligned) :
    Patch c (inserted c epoch rs) η ids ticket rs := by
  let v := p.old.state
  have hg := (epoch_parameters large).1
  have data := keys_sound hg p.hp v.decoder v.shadow v.sound v.pool v.scope (endpointStream p.born)
  have sound := data.1
  have scope := data.2.1
  have added := data.2.2.1
  have pub := keys_published hg p.hp v.decoder v.tag v.shadow v.sound v.pool v.scope
    (p.frame++p.gone) p.published (endpointStream p.born)
  have domain (x) (hx : x∈p.stage.endpoints.root.forget.keys) : x∈Set.Icc (-1) 1 := by
    rcases (added x).mp hx with new_ | old
    · obtain ⟨r,_,seen⟩ := List.mem_flatMap.mp new_
      rcases List.mem_cons.mp seen with rfl|only
      · exact Sentinels.encode_bounded _
      · obtain rfl := List.mem_singleton.mp only;exact Sentinels.encode_bounded _
    · exact v.domain x old
  have sub : SubPublished p.stage v.activity v.tag (catalogs (catalogsOf v.blocks v.parts)) := by
    intro i row rd
    have before := v.published
    exact before i row ((p.published i row).mpr ((pub i row).mp rd))
  let result : Batch.Window c (inserted c epoch rs) [] η :=
    ⟨v.order,p.stage,v.decoder,v.tag,eq,v.point,v.activity,sound,domain,v.blocks,v.parts,v.few,v.ticket,
      sub,v.pool,scope,v.injective,by simp,by simp,by simp⟩
  let current : Catalog c (inserted c epoch rs) η := ⟨result,p.old.registry⟩
  refine ⟨current,p.frame,p.gone,p.drop,pub,p.apart,p.blocks,p.parts,p.few,p.ticketed,p.transform,
    p.now,p.ordered,p.labels,?_⟩
  intro r hr
  have mem (x) (hx : x∈endpoints rs) : x.value c.tag η∈p.stage.endpoints.root.forget.keys := by
    apply (added _).mpr
    left
    rw [born,Sentinels.Symbolic.endpoints_real _ _ _ _ p.ordered]
    exact List.mem_map_of_mem hx
  exact ⟨mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩),
    mem _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
