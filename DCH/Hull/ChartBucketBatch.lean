module

public import DCH.Hull.ChartBucketSupport
import Mathlib.Tactic

/-! The symbolic write-all loop as one pointer-machine routine. Its bound
charges one list step for every command and the extra deletion work for
the exact failed-containment list. The postcondition keeps the current
archive, an index usable by the next call, and the external heap frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Batch
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open scoped Classical

variable {c : Config} {q : Rows 6} {m : Fleet} {epoch : Epoch} {fb : Row} {e : Extras}
variable {N : ℕ} {s : Mem}

private theorem combine {h k r : Rows 6} {f b : Fleet} {e' : Extras} {x y : DB}
    (first : (atExtra c e).step h k m f x) (last : (atExtra c e').step k r f b y) :
    (atExtra c e').step h r m b y := by
  refine ⟨last.joint,last.aligned,first.frame.trans last.frame,fun j => (last.headers j).trans (first.headers j),
    fun j hj => (last.pages j hj).trans (first.pages j hj),?_,fun j hj => (last.dormant j hj).trans (first.dormant j hj),
    fun r hr => (last.descriptors r hr).trans (first.descriptors r hr)⟩
  intro j hj
  have eq := last.extents j hj
  rw [first.headers] at eq
  exact eq.trans (first.extents j hj)

/-- A line outside the edit stream retains both endpoint pointers. -/
def Unchanged (xs : Edits) (start finish : Extras) :=
  ∀j,(∀x∈xs,x.1≠j) → finish .actual (.line j)=start .actual (.line j)

theorem Unchanged.append {xs ys : Edits} {a b d : Extras} (first : Unchanged xs a b)
    (last : Unchanged ys b d) : Unchanged (xs++ys) a d := by
  intro i off
  exact (last i (fun x hx => off _ (List.mem_append_right _ hx))).trans
    (first i (fun x hx => off _ (List.mem_append_left _ hx)))

def Injective (c : Config) := Set.InjOn c.point {j | c.line j}

private theorem one {a b : ℕ} {row chunk : Cell} {i : ℕ} {d : Request} (compare : IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare.clock≤N)
    (old : Archive (atExtra c e) s.heap m epoch q fb) (inj : Injective c) (cursor : Ready s (.ptr a))
    (rd : q.lookup a=some row) (ptr : row 4=.ptr b) (extra : q.lookup b=some chunk)
    (line : c.line i) (desc : row 1=.ptr (c.registry.nodes.address (.line i))) (ok : ValidArgs c q fb row chunk d)
    (bounded : Bounded c (Write.result c epoch i d)) :
    let next := Write.result c epoch i d
    ∃t f e' k,body.Runs s t k (c.space s.heap m+7+spare c) ∧ Ready t (row 0) ∧
      (atExtra c e').step s.heap t.heap m f next.db ∧ Archive (atExtra c e') t.heap f next q fb ∧
      Unchanged [(i,d)] e e' ∧
      (∀src,Support.Catalog (atExtra c e) src epoch fb →
        Support.Field c fb (chunk 1) (chunk 2) d src →
        Support.Catalog (atExtra c e') src next fb) ∧
      c.space t.heap f≤c.space s.heap m+7 ∧
      k+c.potential f next≤c.potential m epoch+Write.budget N c.exponent (Write.forced c epoch i d)+20 := by
  let v := call (fetched s row chunk)
  obtain ⟨head,handles⟩ := valid_fetched s c e desc ok
  have start : Archive (atExtra c e) v.heap m epoch q fb := old
  have room : Bounded (atExtra c e) (written (atExtra c e) epoch i d) := by rw [written_eq];exact bounded
  have args := Write.inputs (s:=v) start handles (Write.registered_unique start line inj) room
  obtain ⟨w,f,k,done⟩ := Write.runs compare v start.index line head d args room
  have archived := done.archived start handles
  have charge := done.paid
  have cost := Write.price_le start.index N i d (At.packet_args args).1
  have bill := charge.trans (Nat.add_le_add_left cost _)
  have step := done.transition
  rw [written_eq] at archived bill step
  obtain ⟨t,run,same,tail⟩ := body_runs cursor (old.reads _ _ rd) ptr (old.reads _ _ extra) done.run
  let e' := (Write.nextConfig (atExtra c e) v i).extra
  refine ⟨t,f,e',k+20,run,tail,?_,?_,?_,?_,?_,?_⟩
  · rw [same];exact step
  · rw [same];exact archived
  · intro j off
    have diff : j≠i := (off _ List.mem_cons_self).symm
    simp [e',Write.nextConfig,Config.publish,diff,atExtra]
  · intro src before keys
    have w : Support.Field (atExtra c e) fb (v.reg (Write.aux 3)) (v.reg (Write.aux 4)) d src := by
      have slots (s : Mem) (j) : (call s).reg j=s.reg (callee j) := rfl
      simp [v,slots,fetched,Store.put,pair,pin]
      exact keys
    have transfer := before.write done w
    rw [written_eq] at transfer
    exact transfer
  · rw [same];exact done.space
  · change k+c.potential f (Write.result c epoch i d)≤
      c.potential m epoch+Write.budget N c.exponent (Write.forced c epoch i d) at bill
    omega

def peak (c : Config) (s : Mem) (m : Fleet) (xs : Edits) :=
  c.space s.heap m+7*xs.length+spare c

structure Done (N : ℕ) (c : Config) (q : Rows 6) (fb : Row) (epoch : Epoch) (xs : Edits)
    (s t : Mem) (m b : Fleet) (e : Extras) (k setup : ℕ) (initial : Extras := c.extra) : Prop where
  untouched : Unchanged xs initial e
  catalog : ∀src,Support.Catalog (atExtra c initial) src epoch fb →
    Support.Links c q src fb (s.reg (upper 0)) xs →
    Support.Catalog (atExtra c e) src (result c epoch xs) fb
  archive : Archive (atExtra c e) t.heap b (result c epoch xs) q fb
  step : (atExtra c e).step s.heap t.heap m b (result c epoch xs).db
  end_ : Ready t .nil
  space : c.space t.heap b≤c.space s.heap m+7*xs.length
  paid : k+c.potential b (result c epoch xs)≤c.potential m epoch+price N c epoch xs+setup

theorem loop_runs (compare : IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare.clock≤N) (inj : Injective c) (xs : Edits)
    (old : Archive (atExtra c e) s.heap m epoch q fb) (p : Word) (cursor : Ready s p)
    (packet : Cells c q fb p xs) (safe : Safe c epoch xs) :
    ∃t b f k,loop.Runs s t k (peak c s m xs) ∧ Done N c q fb epoch xs s t m b f k 1 e := by
  induction xs generalizing e epoch s m p with
  | nil =>
    change p=.nil at packet
    subst p
    have run := Routine.while_done (reg:=upper 2) (body:=body) (test_nil cursor)
    have sz : s.size≤c.space s.heap m := old.index.space
    refine ⟨s,m,e,1,run.mono le_rfl ?_,fun _ _ => rfl,fun _ cat _ => cat,old,
      BucketMemory.Native.Transition.id old.index.joint old.index.aligned,cursor,le_rfl,?_⟩
    · exact sz.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    · have empty : price N c epoch []=0 := by simp [price,failures]
      rw [empty]
      change 1+c.potential m epoch≤c.potential m epoch+0+1
      omega
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    obtain ⟨a,b,row,chunk,rfl,rd,ptr,extra,line,desc,ok,tail⟩ := packet
    obtain ⟨bound,space⟩ := safe
    obtain ⟨u,w,e',k,first,next,step,ready,untouched,carry,grow,pay⟩ :=
      one compare old inj cursor rd ptr extra line desc ok bound
    obtain ⟨t,f,z,l,last,done⟩ := ih ready (row 0) next tail space
    have run := Routine.while_step (test_cons cursor) first last
    have mid : u.size≤peak c u w xs := last.input_size
    have start : s.size≤c.space s.heap m+7+spare c := first.input_size
    refine ⟨t,f,z,k+2+l,run.mono le_rfl ?_,untouched.append done.untouched,?_,done.archive,combine step done.step,done.end_,?_,?_⟩
    · unfold peak at *
      rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · intro src cat links
      obtain ⟨keys,rest⟩ := links.head cursor.1 rd ptr extra
      apply done.catalog src (carry src cat keys)
      rw [next.1];exact rest
    · have := done.space
      rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · rw [price_cons]
      change k+2+l+c.potential f (result c (Write.result c epoch i d) xs)≤_
      have := done.paid
      omega

theorem program_runs (inj : Injective c) (xs : Edits)
    (old : Archive c s.heap m epoch q fb) (packet : Cells c q fb (s.reg (upper 0)) xs)
    (safe : Safe c epoch xs) :
    ∃t b e k,program.Runs s t k (peak c s m xs) ∧ Done IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCompare.clock c q fb epoch xs s t m b e k 6 := by
  obtain ⟨a,init_,same,ready⟩ := init_runs s
  have live : Archive (atExtra c c.extra) a.heap m epoch q fb := by rw [same];exact old
  obtain ⟨t,b,e,k,steps,done⟩ := loop_runs le_rfl inj xs live _ ready packet safe
  have run := Routine.seq_runs (upper 2) init_ steps
  have sz : s.size≤c.space s.heap m := old.index.space
  have cap : peak c a m xs=peak c s m xs := by rw [peak,peak,same]
  refine ⟨t,b,e,k+5,run.mono (by omega) (max_le
    (sz.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) cap.le),
    done.untouched,?_,done.archive,?_,done.end_,?_,?_⟩
  · intro src cat links
    apply done.catalog src cat
    rw [ready.1];exact links
  · rw [←same];exact done.step
  · rw [←same];exact done.space
  · have := done.paid;omega

end DCH.Primal.Physical.ChartIndex.Buckets.Batch
