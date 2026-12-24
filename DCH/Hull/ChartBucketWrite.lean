module

public import DCH.Hull.ChartBucketStage
import Mathlib.Tactic

/-! Physical implementation of the symbolic write to one registered line.
An update runs on one heap from the first owner read through both stores
of the replacement chunk handles. The cleanup charge uses the same
potential on entry and return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Write
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys
open scoped Classical

def commit : Prog := .seq (arg 46) (finish.bank 5)
  ((publish (aux 0) (aux 3) (aux 4) (arg 46)).code (arg 46))
def program : Prog := .seq (arg 46) stage commit

def nextConfig (c : Config) (s : Mem) (i : ℕ) := c.publish i (s.reg (aux 3)) (s.reg (aux 4))

def price (N : ℕ) (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) :=
  2*N+321+(effect c epoch i (packet c d)).allowance c epoch i+c.price

variable {c : Config} {m : Fleet} {epoch : Epoch} {i : ℕ} {d : Request}

private theorem link {h k r : Rows 6} {f b : Fleet} {a z : Word} {x y : DB}
    (first : c.step h k m f x) (last : (c.publish i a z).step k r f b y) :
    (c.publish i a z).step h r m b y := by
  refine ⟨last.joint,last.aligned,first.frame.trans last.frame,fun j => (last.headers j).trans (first.headers j),
    fun j hj => (last.pages j hj).trans (first.pages j hj),?_,fun j hj => (last.dormant j hj).trans (first.dormant j hj),
    fun r hr => (last.descriptors r hr).trans (first.descriptors r hr)⟩
  intro j hj
  have eq := last.extents j hj
  rw [first.headers] at eq
  exact eq.trans (first.extents j hj)

private theorem commit_runs (s : Mem) (old : At c s.heap m epoch) (line : c.line i)
    (room : Registry.Native.Room c.registry (dest d))
    (owner : Option ℕ) (registered : Registry.Native.Room c.registry owner)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg (arg 1)=Registry.Native.page c.registry (dest d))
    (saved : s.reg (arg 44)=Registry.Native.page c.registry owner)
    (again : s.reg (aux 0)=.ptr (c.registry.nodes.address (.line i)))
    (bound : Bounded c (tidied c (home epoch i (dest d)) owner)) :
    let mid := home epoch i (dest d)
    let out := tidied c mid owner
    let next := nextConfig c s i
    ∃t b k,commit.Runs s t k (c.space s.heap m+spare c) ∧ next.step s.heap t.heap m b out.db ∧
      At next t.heap b out ∧ next.space t.heap b≤c.space s.heap m ∧
      k+next.potential b out≤c.potential m mid+237 := by
  obtain ⟨a,b,k,go,step,ready,shrink,pay⟩ :=
    finish_runs (main s) old line (dest d) owner room registered ptr target saved bound
  let z := a.extend (s.extra (K:=5))
  have first := finish.bank_runs (s.extra (K:=5)) go
  rw [main,Store.extend_base] at first
  have keep (j) : z.reg (aux j)=s.reg (aux j) := high a (s.extra (K:=5)) j
  obtain ⟨t,last,end_,done,sz⟩ :=
    publish_runs z ready line (aux 0) (aux 3) (aux 4) (arg 46)
      (aux_ne_arg _ _) (aux_ne_arg _ _) ((keep 0).trans again)
  rw [keep,keep] at end_ done sz
  have run := Routine.seq_runs (arg 46) first last
  have cap : z.size≤c.space s.heap m := ready.space.trans shrink
  refine ⟨t,b,k+7,run.mono (by omega) (max_le le_rfl (cap.trans (Nat.le_add_right _ _))),
    link step end_,done,sz.le.trans shrink,?_⟩
  change k+7+c.potential b (tidied c (home epoch i (dest d)) owner)≤c.potential m (home epoch i (dest d))+237
  omega

theorem reserve_le {h : Rows 6} (old : At c h m epoch) (i : ℕ) (z : Option Placement)
    (active : ∀p∈z,c.active p.node) :
    (effect c epoch i z).reserve c epoch i≤spare c := by
  cases z with
  | none => exact Nat.zero_le _
  | some z =>
    have head := active z rfl
    have count_ := old.count_le head
    simp only [effect]
    cases own : epoch.db.links.actual.owner i with
    | none =>
      change 7+6*count epoch z.node ≤ 14*c.exponent^4+7
      omega
    | some u =>
      have initial := old.count_le (old.joint.registry.room .actual i u own)
      have valid := (BucketMemory.erase_ok _ _ _ old.valid old.distinct i).1.2.1 z.node
      have after_ : count (removed c epoch i) z.node≤c.exponent^4 :=
        valid.2.1.le.trans (((removed c epoch i).db.heaps z.node).epoch.subset.trans
          ((removed_history c epoch i z.node).trans (old.bound _ head)))
      simp only [decideChange]
      cases fits c epoch u z with
      | true => exact Nat.zero_le _
      | false =>
        change max (7+6*count epoch u) (7+6*count (removed c epoch i) z.node)≤14*c.exponent^4+7
        omega

structure Completed (N : ℕ) (c : Config) (s t : Mem) (m b : Fleet) (epoch out : Epoch)
    (i : ℕ) (d : Request) (work : ℕ) : Prop where
  run : program.Runs s t work (c.space s.heap m+7+spare c)
  transition : (nextConfig c s i).step s.heap t.heap m b out.db
  ready : At (nextConfig c s i) t.heap b out
  space : (nextConfig c s i).space t.heap b≤c.space s.heap m+7
  paid : work+(nextConfig c s i).potential b out≤c.potential m epoch+price N c epoch i d
  canonical : out.db.links.canonical.owner=Function.update epoch.db.links.canonical.owner i (dest d)
  dense : (∀u,¬epoch.db.links.dirty u) → ∀u,¬out.db.links.dirty u

theorem runs {N : ℕ} (compare : NavigationCompare.clock≤N)
    (s : Mem) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) (d : Request)
    (ok : Inputs c epoch i (main s) (packet c d)) (bound : Bounded c (written c epoch i d)) :
    ∃t b k,Completed N c s t m b epoch (written c epoch i d) i d k := by
  obtain ⟨room,target⟩ := At.packet_args ok
  obtain ⟨a,f,k,first,line_,dest_,owner_,again,low,high_⟩ := stage_runs compare s old line ptr d ok
  obtain ⟨t,b,l,last,step,ready,sz,pay⟩ :=
    commit_runs a first.ready line room (epoch.db.links.actual.owner i)
      (old.joint.registry.room .actual i) (line_.trans ptr) (dest_.trans target) owner_ (again.trans ptr) bound
  have equal : nextConfig c a i=nextConfig c s i := by rw [nextConfig,low,high_];rfl
  rw [equal] at step ready sz pay
  have run := Routine.seq_runs (arg 46) first.run last
  have grow := first.space
  have reserve_ := reserve_le old i (packet c d) (by
    intro p hp
    have out : (packet c d).map Placement.node=dest d := by cases d <;> rfl
    apply room
    rw [←out,show packet c d=some p from hp];rfl)
  have facts := old.restored first.ready
  refine ⟨t,b,k+1+l,run.mono le_rfl (max_le (by omega) (Nat.add_le_add_right grow _)),
    link first.transition step,⟨⟨ready.routing.rows,ready.routing.active⟩,ready.joint,ready.aligned,
      ready.valid,ready.distinct,ready.bound⟩,
    sz.trans grow,?_,facts.1,facts.2⟩
  have bill := first.paid
  have increase := Nat.mul_le_mul_left c.price ((old.revision first.ready).bad old.valid.1 c)
  rw [Nat.mul_add,Nat.mul_one] at increase
  change l+(nextConfig c s i).potential b (written c epoch i d)≤c.potential f (reassigned c epoch i d)+237 at pay
  unfold Config.potential price at *
  omega

/-- The executed heap transition agrees with the same symbolic write
used by the tagged interval-tree update, including its bounds function. -/
theorem symbolic_write_runs
    (s : Mem) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) (d : Request)
    (ok : Inputs c epoch i (main s) (packet c d))
    (bound : Bounded c (IntervalTree.Sentinels.Symbolic.write baseHeap.toVerticalHeap c.point
      (IntervalTree.Sentinels.Symbolic.powers c.tag) epoch i d).ret.data) :
    let out := (IntervalTree.Sentinels.Symbolic.write baseHeap.toVerticalHeap c.point
      (IntervalTree.Sentinels.Symbolic.powers c.tag) epoch i d).ret.data
    ∃t b k,Completed NavigationCompare.clock c s t m b epoch out i d k := by
  dsimp only
  rw [←written_eq] at bound ⊢
  exact runs le_rfl s old line ptr d ok bound

end DCH.Primal.Physical.ChartIndex.Buckets.Write
