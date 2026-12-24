module

public import DCH.Hull.ChartBucketBound
import Mathlib.Tactic

/-! Restore the separated publication invariant after the concrete
schedule. The endpoint tree and pool are unchanged, so the output can
start another report pass without a fresh hypothesis for its prefixes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report editReal writeAll_real)
open Batch (Edits atExtra Extras)
open Packet (Catalog ValidEdits Current)
open Maintenance
open scoped Classical

theorem writes_sub {H : Type} {D : ℕ→ℕ} {g A} (hp : VerticalHeap H D)
    (point : ℕ→Point) (tag : Point→ℕ) (s : Maintenance.Mutable H) (v : Sound hp point g A s)
    (all : List Maintenance.Payload) (pub : SubPublished s A tag all)
    (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (es : List Edit) (reg_ : ∀ e ∈ es,e.1 ∈ pool) (good : ∀ e ∈ es,∀ t,e.2=some t → t.Good s)
    (rows : ∀ e ∈ es,∀ t,e.2=some t → mentions tag all e.1 (projection t)) :
    SubPublished (Maintenance.writeAll hp point s es).ret (afterActivity A es) tag all := by
  induction es generalizing s A with
  | nil => exact pub
  | cons e es ih =>
    obtain ⟨i,d⟩ := e
    have used := reg_ (i,d) List.mem_cons_self
    have fresh (k) (kept : s.db.links.actual.owner k≠none) (eq : point k=point i) : k=i := by
      obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp kept
      exact inj (scope k u hu) used eq
    have post := write_sound hp point s v i fresh d (good _ List.mem_cons_self)
    have publ := write_sub hp point tag s v all pub i fresh d (rows _ List.mem_cons_self)
    exact ih _ post publ (write_within hp point s v pool scope i used inj d)
      (fun e he => reg_ e (.tail _ he)) (fun e he => good e (.tail _ he)) (fun e he => rows e (.tail _ he))

variable {c : Config} {epoch : Epoch} {ticket : Point→ℕ} {xs : Edits}
variable {q : Rows 6} {fb : Row} {w : Word} {rs : List Report}

def Admissible (c : Config) (epoch : Epoch) (xs : Edits) :=
  ∀ᶠ η in PositiveLimit,∃p : Catalog c epoch η,ValidEdits p xs

theorem reports_admissible (pub : Available c epoch ticket rs) (stack : Input c q fb ticket w rs) :
    Admissible c epoch (schedule c epoch ticket rs) := by
  filter_upwards [pub,located c epoch rs] with η vis loc
  obtain ⟨p,h⟩ := vis
  exact ⟨p,(valid h stack loc).1⟩

theorem Admissible.after (ok : Admissible c epoch xs) (e : Extras) :
    Current (atExtra c e) (Batch.result c epoch xs) := by
  filter_upwards [ok,(writeAll_real baseHeap.toVerticalHeap c.point c.tag epoch xs).2] with η actual aligned
  obtain ⟨p,proof⟩ := actual
  let v := p.state
  let edits := xs.map (editReal c.tag η)
  let hp := Relabel.both baseHeap.toVerticalHeap v.order
  let next := (Maintenance.writeAll hp v.decoder v.shadow edits).ret
  have post := writeAll_sound hp v.decoder v.shadow v.sound v.pool v.scope v.injective edits
    proof.enrolled proof.good
  have pub := writes_sub hp v.decoder v.tag v.shadow v.sound _ v.published v.pool v.scope v.injective
    edits proof.enrolled proof.good proof.rows
  have match_ : (Maintenance.writeAll baseHeap.toVerticalHeap c.point (epoch.real c.tag η) edits).ret=
      (Batch.result c epoch xs).real c.tag η := congrArg Cslib.Algorithms.Lean.TimeM.ret aligned
  rw [v.state,v.point,(Relabel.writes_projects _ _ _ _ _).1] at match_
  have keys : next.endpoints=v.shadow.endpoints := post.2.2.1
  let kept : Batch.Window (atExtra c e) (Batch.result c epoch xs) [] η :=
    ⟨v.order,next,v.decoder,v.tag,match_.symm,v.point,afterActivity v.activity edits,post.1,
      by rw [keys];exact v.domain,v.blocks,v.parts,v.few,v.ticket,pub,v.pool,post.2.1,v.injective,
      by simp,by simp,by simp⟩
  exact ⟨kept,p.registry⟩

theorem Capacity.after (room : Capacity c epoch) (xs : Edits) (e : Extras) :
    Capacity (atExtra c e) (Batch.result c epoch xs) := by
  filter_upwards [room] with η le
  change (((Batch.result c epoch xs).tree.real c.tag η).root.forget.keys).length≤2^(c.exponent+6)
  rw [Buckets.Payload.tree]
  exact le

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
