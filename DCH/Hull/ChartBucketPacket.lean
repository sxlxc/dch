module

public import DCH.Hull.ChartBucketCopy
public import DCH.Hull.ChartBucketSweep
import Mathlib.Tactic

/-! Call the native writer with the freshly constructed packet and
release every temporary allocation on return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Packet
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Batch (Cell Edits Extras atExtra)
open Payload (Built Source)
open BucketMemory.Native.Historical (lift lift_runs gather returned returned_in)
open Merger.Physical.BridgeCode (Script Atom ops)
open Arena (head null front)
open scoped Classical

abbrev R := Write.R+5+3
abbrev Mem := Store (R+4) 6
abbrev Prog := Routine (R+4) 6
abbrev Code := Script (R+4) 6
def pin (j : Fin 47) : Fin (R+4) := Fin.castAdd 12 (NavigationRoute.port j)
def batch (j : Fin 3) := Fin.castAdd 4 (Batch.upper j)
def small (s : Mem) := gather (n:=14) (by decide) (s.base (K:=12))

def transfer : Code := ops [.assignment (.copy (pin 4) (batch 0)),
  .assignment (.copy (pin 5) (head R)),.assignment (.clear (null R))]
def make : Prog := .seq (null R) ((lift Payload.program (by decide)).bank 12) (transfer.code (null R))
def post : Prog := .seq (null R) (Batch.program.bank 4) (Arena.sweepFrom R 4 5)
def program : Prog := .seq (null R) make post

def peak (c : Config) (h : Rows 6) (m : Fleet) (xs : Edits) :=
  c.space h m + 8*xs.length + 1 + spare c

structure Prepared (c : Config) (base q : Rows 6) (fb : Row) (xs : Edits) (t : Mem) (chunk : Cell) : Prop where
  output : ∃view g ids,Built c fb base q t.heap view chunk g ids xs ∧
    Payload.NoScalar view (ids++[g]) ∧ t.reg (batch 0)=front ids .nil ∧
    t.reg (head R)=front (ids++[g]) .nil ∧ t.reg (null R)=.nil

variable {c : Config} {fb : Row} {q base : Rows 6} {epoch : Epoch} {m : Fleet} {xs : Edits}
variable {N : ℕ}

theorem make_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (ptr : ∀x,s.reg (pin 0)≠.scalar x)
    (input : Source c q fb (Payload.group (s.reg (pin 0)) (s.reg (pin 1)) (s.reg (pin 2)))
      (s.reg (pin 3)) xs.reverse) :
    ∃t,make.Runs s t (32*xs.length+28) (s.size+1+xs.length) ∧ Prepared c s.heap q fb xs t
      (Payload.group (s.reg (pin 0)) (s.reg (pin 1)) (s.reg (pin 2))) := by
  obtain ⟨v,g,ids,view,run,built,cursor⟩ :=
    Payload.program_runs (s:=small s) old.reads xs input
  let f := (show 14≤47 by decide)
  let a := s.base (K:=12)
  let x := returned f a v
  let u : Mem := x.extend (s.extra (K:=12))
  have call := (lift Payload.program f).bank_runs (s.extra (K:=12))
    (lift_runs Payload.program (fit:=f) a run)
  rw [Store.extend_base] at call
  have keep (j) : u.reg (pin j)=x.reg (NavigationRoute.port j) := by simp [u,Store.extend,pin]
  have first : u.reg (pin 4)=front ids .nil :=
    (keep 4).trans ((returned_in f a v 4).trans cursor.first)
  have spine : u.reg (pin 5)=front (ids++[g]) .nil :=
    (keep 5).trans ((returned_in f a v 5).trans cursor.head_)
  let t := ((u.put (batch 0) (front ids .nil)).put (head R) (front (ids++[g]) .nil)).put (null R) .nil
  have ne : pin 5≠batch 0 := by
    change Fin.castAdd 4 (Batch.pin 5) ≠ Fin.castAdd 4 (Batch.upper 0)
    simp [Batch.pin]
  have ev : transfer.exec u=some t := by
    simp [transfer,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,first,spine,ne,t]
  have ok := Routine.seq_runs (null R) call (transfer.sound (null R) ev).1
  have size : u.size≤s.size+1+xs.length := call.output_size
  have ne' (i : Fin 4) : batch 0≠Fin.natAdd R i := by
    intro eq
    have h := congrArg Fin.val eq
    change (Batch.upper 0).val=R+i.val at h
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Batch.upper 0).isLt (Nat.le_add_right R i.val)) h
  have out : t.reg (batch 0)=front ids .nil := by simp [t,Store.put,head,null,ne']
  have hd : t.reg (head R)=front (ids++[g]) .nil := by simp [t,Store.put,head,null]
  have nil_ : t.reg (null R)=.nil := by simp [t,Store.put]
  exact ⟨t,ok.mono (by change 32*xs.length+21+1+6≤_;omega) (by exact max_le le_rfl size),
    ⟨view,g,ids,built,built.noScalar ptr,out,hd,nil_⟩⟩

structure Done (N : ℕ) (c : Config) (q : Rows 6) (fb : Row) (epoch : Epoch) (xs : Edits)
    (base final : Rows 6) (m b : Fleet) (e : Extras) (k setup : ℕ) (initial : Extras := c.extra)
    (accept : Rows 6 → Prop := fun _ => True) : Prop where
  catalog : ∀src, Support.Catalog (atExtra c initial) src epoch fb → accept src →
    Support.Catalog (atExtra c e) src (Batch.result c epoch xs) fb
  untouched : Batch.Unchanged xs initial e
  archive : Archive (atExtra c e) final b (Batch.result c epoch xs) q fb
  step : (atExtra c e).step base final m b (Batch.result c epoch xs).db
  space : c.space final b≤c.space base m+7*xs.length
  paid : k+c.potential b (Batch.result c epoch xs)≤c.potential m epoch+Batch.price N c epoch xs+setup

private theorem batch_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Batch.Mem)
    (a : Archive c s.heap m epoch q fb) (cells : Batch.Cells c q fb (s.reg (Batch.upper 0)) xs)
    (safe : Batch.Safe c epoch xs) :
    ∃t b e k,Batch.program.Runs s t k (Batch.peak c s m xs) ∧ Batch.Done N c q fb epoch xs s t m b e k 6 := by
  subst N
  exact Batch.program_runs inj xs a cells safe

theorem post_runs {chunk : Cell} (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Mem) (old : Archive c base m epoch q fb)
    (input : Prepared c base q fb xs s chunk) (safe : Batch.Safe c epoch xs) :
    ∃t b e k,post.Runs s t k (peak c base m xs) ∧
      Done N c q fb epoch xs base t.heap m b e k (4*xs.length+12) c.extra
        (Support.Group c fb (chunk 1) (chunk 2) xs) := by
  obtain ⟨view,g,ids,built,noScalar,first,spine,zero⟩ := input.output
  let a := s.base (K:=4)
  have cells : Batch.Cells c view fb (a.reg (Batch.upper 0)) xs := by
    rw [show a.reg (Batch.upper 0)=_ from first]
    exact built.edits
  obtain ⟨u,b,e,k,run,done⟩ := batch_runs limit inj a (built.temp.extend old) cells safe
  let v := u.extend (s.extra (K:=4))
  have call := Batch.program.bank_runs (s.extra (K:=4)) run
  rw [show a=s.base (K:=4) from rfl,Store.extend_base] at call
  have head_ : v.reg (head R)=front (ids++[g]) .nil := by
    simpa [v,head,Store.extend,Store.extra] using spine
  have null_ : v.reg (null R)=.nil := by simpa [v,null,Store.extend,Store.extra] using zero
  obtain ⟨t,sweep,heap,_⟩ := Arena.sweepFrom_runs 5 v _ built.temp.unique
    (built.temp.survive old.index done.step) head_ null_
  have both := Routine.seq_runs (null R) call sweep
  have size : v.size≤Batch.peak c a m xs := run.output_size
  have len : (ids++[g]).length=xs.length+1 := by simp [built.size]
  have eq : c.space a.heap m=c.space base m+(xs.length+1) := by
    rw [←len];exact built.temp.space old.index
  have cap : Batch.peak c a m xs=peak c base m xs := by
    rw [Batch.peak,peak,eq];omega
  rw [len] at both
  refine ⟨t,b,e,_,both.mono le_rfl (by rw [←cap];exact max_le le_rfl size),?_,done.untouched,?_,?_,?_,?_⟩
  · intro src cat args
    apply done.catalog src cat
    rw [show a.reg (Batch.upper 0)=_ from first]
    exact built.links src args
  · rw [heap];exact built.temp.restore old noScalar done.step done.archive
  · rw [heap];exact built.temp.release old.index done.step
  · rw [heap]
    have clean : c.space (Arena.clearedRows v.heap (ids++[g])) b+(ids++[g]).length=c.space u.heap b :=
      built.temp.cost old.index done.step
    have grow := done.space
    omega
  · have := done.paid
    omega

theorem program_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Mem) (old : Archive c s.heap m epoch q fb)
    (ptr : ∀x,s.reg (pin 0)≠.scalar x)
    (input : Source c q fb (Payload.group (s.reg (pin 0)) (s.reg (pin 1)) (s.reg (pin 2)))
      (s.reg (pin 3)) xs.reverse) (safe : Batch.Safe c epoch xs) :
    ∃t b e k,program.Runs s t k (peak c s.heap m xs) ∧
      Done N c q fb epoch xs s.heap t.heap m b e k (36*xs.length+41) c.extra
        (Support.Group c fb (s.reg (pin 1)) (s.reg (pin 2)) xs) := by
  obtain ⟨a,copy,ready⟩ := make_runs (xs:=xs) s old ptr input
  obtain ⟨t,b,e,k,edit,done⟩ := post_runs limit inj a old ready safe
  have size : s.size≤c.space s.heap m := old.index.space
  have both := Routine.seq_runs (null R) copy edit
  refine ⟨_,_,_,_,both.mono le_rfl (by unfold peak;omega),done.catalog,done.untouched,done.archive,done.step,done.space,?_⟩
  have := done.paid
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Packet
