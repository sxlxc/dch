module

public import DCH.Hull.ChartBucketFirstStage
import Mathlib.Tactic

/-! One complete first publication, from a raw report and a retirement
list on an empty physical hierarchy. The clock pays for the structural
pass, the retirement sweep, every location query, the resident edits and
the reclamation of temporary packets. The failures and final catalog
refer to the same separated pre-state as the logical transaction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open DCH.Primal.Physical.ChartIndex.Buckets.Stream (Mem)
open Batch (atExtra Extras)
open Maintenance
open scoped Classical

def publish : Stream.Prog := .seq (Stream.high 4) stage Stream.transaction

variable {c post : Config} {epoch : Epoch} {r : Report} {q q' : Rows 6} {fb : Row} {m b : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ} {N : ℕ}

def Charge (N : ℕ) (c : Config) (epoch : Epoch) (r : Report) (ids : List ℕ)
    (ticket : Point→ℕ) (m : Fleet) (post : Config) (b : Fleet) (k : ℕ) :=
  ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket [r],p.Simple →
    (Stream.actual c epoch ids ticket [r]).real c.tag η=Relabel.mutable p.old.state.order p.final ∧
    p.Published ∧
    k+post.potential b (Stream.actual c epoch ids ticket [r]) ≤ c.potential m epoch+
      (Stream.cost N c.exponent 1 (ids.length+(reportHandles p.old.state.tag p.born).length)
        p.tested.length+41489)

structure Published (N : ℕ) (c : Config) (epoch : Epoch) (r : Report) (q : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (s t : Mem) (m : Fleet) (post : Config) (b : Fleet)
    (q' : Rows 6) (k : ℕ) : Prop where
  root : t.reg (Stream.high 1)=post.root
  current : Archive post t.heap b (Stream.actual c epoch ids ticket [r]) q' fb
  stable : Stream.Stable post t.heap b (Stream.actual c epoch ids ticket [r]) fb (t.reg (Stream.high 2))
  catalog : Packet.Current post (Stream.actual c epoch ids ticket [r])
  capacity : Stream.Capacity post (Stream.actual c epoch ids ticket [r])
  reads : Preserves q q'
  point : post.point=c.point
  tag : post.tag=c.tag
  exponent : post.exponent=c.exponent
  line : ∀j,post.line j ↔ c.line j
  labels : ∀j,c.line j → post.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  space : post.space t.heap b≤c.space s.heap m+92+7*(ids.length+Stream.count [r])
  paid : Charge N c epoch r ids ticket m post b k

theorem fee {s a t f e k} (one : Staged c epoch r q fb s a m post f q')
    (two : Stream.Installed N post epoch q' fb ids ticket [r] a t f b e k) :
    Charge N c epoch r ids ticket m (atExtra post e) b (41440+k) := by
  have tag := one.next.tag
  have point := one.next.point
  have exp := one.next.exponent
  obtain ⟨rc,ec,pc,nc,xc,tc,wc,jc⟩ := c
  obtain ⟨rp,ep,pp,np,xp,tp,wp,jp⟩ := post
  dsimp only at tag point exp
  subst xp tp jp
  let C : Config := ⟨rp,ep,pp,np,xc,tc,wp,jc⟩
  filter_upwards [two.shadow] with η proj
  intro p simple
  let w := p.old.state
  let cur : Packet.Catalog C epoch η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      fun j hj => p.old.registry j ((one.next.line j).mp hj)⟩
  let v : Stream.Plan C epoch η ids ticket [r] :=
    ⟨cur,p.frame,p.gone,p.drop,p.published,p.apart,p.blocks,p.parts,p.few,p.ticketed,p.transform,
      p.now,p.ordered,p.labels,p.past,p.track,p.room⟩
  obtain ⟨aligned,pub,paid⟩ := proj v simple
  refine ⟨aligned,pub,?_⟩
  change 41440+k+C.potential b (Stream.actual C epoch ids ticket [r])≤_+
    (Stream.cost N jc [r].length (ids.length+(reportHandles v.old.state.tag v.born).length) v.tested.length+41489)
  have start := one.paid
  unfold C
  omega

theorem publish_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (s : Mem) (old : Archive c s.heap m epoch q fb) (large : 256≤c.exponent)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r])
    (gone : Packet.LineStack c q (Stream.oldLines s) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (Stream.high 0)) [r]) :
    ∃t post b q' k,publish.Runs s t k (Stream.maximum c s.heap m ids [r]+92) ∧
      Published N c epoch r q fb ids ticket s t m post b q' k := by
  obtain ⟨a,d,f,q',first,one⟩ := stage_runs s old empty blank logical born
  have newLarge : 256≤d.exponent := one.next.exponent ▸ large
  have lines := one.next.gone _ _ gone
  have reports := one.next.born _ _ _ born
  rw [←one.lines] at lines
  rw [←one.cursor] at reports
  obtain ⟨t,b,e,k,run,two⟩ := Stream.install_runs newLarge a one.current one.stable one.root lines reports
    (one.next.logical _ _ _ _ logical)
  rw [limit] at two
  have both := Routine.seq_runs (Stream.high 4) first run
  have eq : Stream.actual d epoch ids ticket [r]=Stream.actual c epoch ids ticket [r] := by
    unfold Stream.actual
    rw [one.next.point,one.next.tag,one.next.exponent]
  have sz : s.size≤c.space s.heap m := old.index.space
  have space := one.space
  refine ⟨t,atExtra d e,b,q',41440+k,both.mono le_rfl ?_,two.completed.ready.root,
    ?_,?_,?_,?_,one.next.reads,one.next.point,one.next.tag,one.next.exponent,
    one.next.line,one.next.labels,?_,fee one two⟩
  · unfold Stream.maximum spare
    rw [one.next.exponent]
    omega
  · rw [←eq];exact two.state
  · rw [←eq];exact two.completed.hierarchy
  · rw [←eq];exact two.completed.current
  · rw [←eq];exact two.completed.capacity
  · exact two.physical.trans (Nat.add_le_add_right space _)

end DCH.Primal.Physical.ChartIndex.Buckets.First
