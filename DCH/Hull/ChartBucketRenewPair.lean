module

public import DCH.Hull.ChartBucketRenewHit
import Mathlib.Tactic

/-! Read both endpoints from a physical report, preserving the
report traversal state, the retirement cursor and the published root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report endpoints)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open Seek Seek.Up
open scoped Classical


abbrev width := Carry.size+7
abbrev Mem := PointerMachine.Store width 6
abbrev Prog := Routine width 6
abbrev Code := Script width 6

def low (i : Fin 47) := Fin.castAdd 7 (Carry.route i)
def high (i : Fin 7) := Fin.natAdd Carry.size i
@[simp] theorem low_inj {i j} : low i=low j ↔ i=j := by
  simp [low,Carry.route,Up.port]
@[simp] theorem high_inj {i j} : high i=high j ↔ i=j := by simp [high]
@[simp] theorem separated (i j) : low i≠high j := by
  intro eq
  have val := congrArg Fin.val eq
  change (Carry.route i).val=Carry.size+j.val at val
  have lt : (Carry.route i).val<Carry.size := (Carry.route i).isLt
  omega
@[simp] theorem apart (i j) : high i≠low j := Ne.symm (separated j i)

def setup (field : Fin 6) : Code := ops [
  .read (high 4) field (low 22),.assignment (.copy (high 1) (low 20)),
  .assignment (.copy (high 2) (low 21))]
def seek (field : Fin 6) : Prog := .seq (high 6) ((setup field).code (high 6)) (Carry.program.bank 7)
def pair : Prog := .seq (high 6) (seek 2) (seek 3)

def keyStep (N M : ℕ) (c : Config) (idx : Epoch) (x : Leaf) := 7+hitCharge N M c idx x
def pairStep (N M : ℕ) (c : Config) (idx : Epoch) (r : Report) :=
  keyStep N M c idx r.lo+1+keyStep N M c (First.reserve idx) r.hi

variable {c : Config} {idx : Epoch} {fb : Row} {x : Leaf} {q : Rows 6} {k j i N M : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {row : Batch.Cell} {r : Report}

theorem seek_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Mem) (old : Archive c s.heap m idx q fb)
    (ready : Stream.Stable c s.heap m idx fb (s.reg (high 2)))
    (root : idx.tree.root=.live (k+1) t) (cached : Cached idx.tree.extents (k+1) t)
    (field : Fin 6) (arg : s.reg (high 4)=.ptr j) (rd : q.lookup j=some row) (key : row field=.ptr i)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (atNode : s.reg (high 1)=c.root) (hit : order c x (k+1) t=.eq) :
    ∃dst,(seek field).Runs s dst (keyStep N M c idx x) (s.size+1+Seek.count c x (k+1) t) ∧
      dst.heap=s.heap ∧ (∀j,dst.reg (high j)=s.reg (high j)) := by
  let v := ((s.put (low 22) (.ptr i)).put (low 20) (s.reg (high 1))).put (low 21) (s.reg (high 2))
  have ev : (setup field).exec s=some v := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,arg,old.reads _ _ rd,key]
  have one : v.reg (low 22)=.ptr i := by simp [v,Store.put]
  have two : v.reg (low 20)=c.root := by simp [v,Store.put,atNode]
  have three : v.reg (low 21)=s.reg (high 2) := by simp [v,Store.put]
  obtain ⟨u,run,same,_⟩ := wide_runs limit compareTime (v.base (K:=7)) old ready root cached input one two three hit
  have lifted := Carry.program.bank_runs (v.extra (R:=Carry.size) (K:=7)) run
  rw [Store.extend_base] at lifted
  have all_ := Routine.seq_runs (high 6) ((setup field).sound (high 6) ev).1 lifted
  have eq : (v.base (R:=Carry.size) (K:=7)).size=s.size := rfl
  refine ⟨_,all_.mono (by rw [show (setup field).cost=6 from rfl];rfl) (by rw [eq];omega),same,?_⟩
  intro j
  change (u.extend _).reg (Fin.natAdd Carry.size j)=_
  simp only [Store.extend,Fin.addCases_right,Store.extra]
  change v.reg (high j)=_
  simp [v,Store.put]

theorem pair_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Mem) (old : Archive c s.heap m idx q fb)
    (ready : Stream.Stable c s.heap m idx fb (s.reg (high 2)))
    (root : idx.tree.root=.live (k+1) t) (cached : Cached idx.tree.extents (k+1) t)
    (arg : s.reg (high 4)=.ptr j) (rd : q.lookup j=some row)
    (keys : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag r.lo) (Key.named c.tag r.hi))
    (atNode : s.reg (high 1)=c.root)
    (lo : order c r.lo (k+1) t=.eq) (hi : order c r.hi (k+1) t=.eq) :
    ∃dst,pair.Runs s dst (pairStep N M c idx r)
      (s.size+1+max (Seek.count c r.lo (k+1) t) (Seek.count c r.hi (k+1) t)) ∧
      dst.heap=s.heap ∧ (∀j,dst.reg (high j)=s.reg (high j)) := by
  obtain ⟨l,h,one,two,key1,key2⟩ := keys
  obtain ⟨v,first,heap,save⟩ := seek_runs limit compareTime s old ready root cached 2 arg rd one key1 atNode lo
  have promoted : Archive c v.heap m (First.reserve idx) q fb := heap.symm ▸ First.reserve_ok old
  have stable : Stream.Stable c v.heap m (First.reserve idx) fb (v.reg (high 2)) := by
    rw [save,heap];exact stable_reserve ready
  obtain ⟨u,second,end_,saved⟩ := seek_runs limit compareTime v promoted stable root cached 3
    ((save _).trans arg) rd two key2 ((save _).trans atNode) hi
  have cost := Routine.seq_runs (high 6) first second
  have size : v.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨u,cost.mono le_rfl (by omega),end_.trans heap,fun j => (saved j).trans (save j)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
