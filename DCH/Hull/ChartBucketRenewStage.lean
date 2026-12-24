module

public import DCH.Hull.ChartBucketRenewLoop
import Mathlib.Tactic

/-! Hand the verified key pass directly to the existing native
transaction program. Restore the original cursor for the second pass. -/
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


def pass (i : Fin (Stream.R+5)) : Fin width := Fin.castAdd 8 i
def start (i : Fin 5) := pass (Stream.high i)
def oldLines := pass (Stream.pin 3)
def restore : Code := ops [
  .assignment (.copy (high 0) (start 0)),.assignment (.copy (high 1) (start 1)),
  .assignment (.copy (high 2) (start 2)),.assignment (.copy (high 3) oldLines)]
def restored (s : Mem) :=
  (((s.put (start 0) (s.reg (high 0))).put (start 1) (s.reg (high 1))).put
    (start 2) (s.reg (high 2))).put oldLines (s.reg (high 3))
def stage : Prog := .seq (high 6) keysProgram (restore.code (high 6))
def publish : Prog := .seq (high 6) stage (Stream.transaction.bank 8)
def asStream (s : Mem) : Stream.Mem := s.base (K:=8)

@[simp] theorem high_other (i j) : high i≠pass j := by
  intro h
  have eq := congrArg Fin.val h
  change Carry.size+i.val=j.val at eq
  have lt : j.val<PageKeyMachine.Width+64 := j.isLt
  change PageKeyMachine.Width+65+i.val=j.val at eq
  omega

@[simp] theorem high_start (i j) : high i≠start j := high_other i _
@[simp] theorem start_inj {i j} : start i=start j ↔ i=j := by simp [start,pass]
@[simp] theorem old_ne (i) : oldLines≠start i := by
  simp only [oldLines,start,pass,ne_eq,Fin.castAdd_inj]
  exact Stream.ne_high _ _
@[simp] theorem start_ne (i) : start i≠oldLines := Ne.symm (old_ne i)

theorem restore_runs (s : Mem) :
    ∃u,(restore.code (high 6)).Runs s u 8 s.size ∧ u.heap=s.heap ∧
      (asStream u).reg (Stream.high 0)=s.reg (high 0) ∧
      (asStream u).reg (Stream.high 1)=s.reg (high 1) ∧
      (asStream u).reg (Stream.high 2)=s.reg (high 2) ∧
      Stream.oldLines (asStream u)=s.reg (high 3) ∧
      (∀i,u.reg (high i)=s.reg (high i)) := by
  have exec : restore.exec s=some (restored s) := by
    simp [restore,ops,Script.exec,Atom.exec,Assignment.eval,restored,Store.put]
  refine ⟨restored s,(restore.sound (high 6) exec).1,rfl,?_⟩
  change (restored s).reg (start 0)=_ ∧ (restored s).reg (start 1)=_ ∧
    (restored s).reg (start 2)=_ ∧ (restored s).reg oldLines=_ ∧ _
  have avoid (i) : high i≠oldLines := high_other i _
  simp [restored,Store.put,avoid]

structure Staged (c : Config) (idx : Epoch) (q : Rows 6) (fb : Row) (m : Fleet)
    (rs : List Report) (s u : Mem) : Prop where
  heap : u.heap=s.heap
  state : Archive c u.heap m (Stream.inserted c idx rs) q fb
  ready : Stream.Stable c u.heap m (Stream.inserted c idx rs) fb ((asStream u).reg (Stream.high 2))
  root : (asStream u).reg (Stream.high 1)=c.root
  lines : Stream.oldLines (asStream u)=s.reg (high 3)
  packet : (asStream u).reg (Stream.high 0)=s.reg (high 0)
  potential : c.potential m (Stream.inserted c idx rs)=c.potential m idx
  resident : u.reg (high 1)=c.root
  side : u.reg (high 2)=(asStream u).reg (Stream.high 2)
  saved : u.reg (high 2)=s.reg (high 2)

variable {c : Config} {idx : Epoch} {fb : Row} {q : Rows 6} {k N M : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {rs : List Report} {ticket : Point→ℕ}

theorem stage_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Mem) (old : Archive c s.heap m idx q fb)
    (ready : Stream.Stable c s.heap m idx fb (s.reg (high 2)))
    (ptr : s.reg (high 1)=c.root) (input : Stream.Input c q fb ticket (s.reg (high 0)) rs)
    (ok : Available c idx rs) :
    ∃dst,stage.Runs s dst (work N M c idx rs+17) (s.size+peak c idx rs) ∧ Staged c idx q fb m rs s dst := by
  obtain ⟨u,first,same,cur⟩ := init s ptr
  obtain ⟨v,loop_,done⟩ := loop_runs limit compareTime u (same.heap.symm ▸ old)
    (same.heap.symm ▸ ready) cur input ok
  obtain ⟨dst,last,heap,packet,resident,side,lines,kept⟩ := restore_runs v
  have all_ := Routine.seq_runs (high 6) (Routine.seq_runs (high 6) first loop_) last
  have prior : dst.heap=s.heap := heap.trans (done.heap.trans same.heap)
  have us : u.size=s.size := congrArg (fun h => h.keys.card) same.heap
  have vs : v.size=u.size := congrArg (fun h => h.keys.card) done.heap
  have reg (j) (hj : j≤3) := (done.kept j hj).trans (same.kept j hj)
  obtain ⟨a,b,p⟩ := next_state old ready ok
  refine ⟨dst,all_.mono (by omega) (by omega),prior,prior.symm ▸ a,?_,
    resident.trans ((reg 1 (by decide)).trans ptr),lines.trans (reg 3 (by decide)),
    packet.trans (reg 0 (by decide)),p,(kept _).trans ((reg 1 (by decide)).trans ptr),
      (kept _).trans side.symm,(kept _).trans (reg 2 (by decide))⟩
  rw [side,reg 2 (by decide),prior]
  exact b

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
