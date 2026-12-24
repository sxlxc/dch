module

public import DCH.Hull.ChartGroupWriterQueue
import Mathlib.Tactic

/-! Expand the entire insertion queue and put the fully materialized commands in functional order. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer.Catalog (SCall)
variable {ch : Native.Change} {changes : List Native.Change} {calls rest : List SCall}
  {h : ℕ}


def commandHeaders (c : Config) (fb : Row) : Headers A (fun m => Ready c (mask m A) fb) where
  body := fun m w a b call => w=.nil ∧ Presents c (mask m A) fb a b call
  nil := Iff.rfl
  cons := by intros;rw [Ready];simp only [and_assoc]
  stable := fun q ext => ⟨q.1,q.2.kept ext⟩
  more := Ready.more

def copyQueue : Script26 := assign (.copy 22 16)
def reorder : Program26 := .seq 0 (copyQueue.code 0) (invert.bank 6)

theorem reorder_runs (s : Bank) (room : Buffer A (core s) m frame)
    (stack : Ready c (mask m A) fb (s.reg 22) calls.reverse) :
    ∃t k,reorder.Runs s t (37*calls.length+13) (s.size+calls.length) ∧
      Buffer A (core t) k frame ∧ Preserves m k ∧ Ready c (mask k A) fb (t.reg 16) calls := by
  let u := s.put 16 (s.reg 22)
  have ev : copyQueue.exec s=some u := rfl
  obtain ⟨v,k,loop,done_,ext,data⟩ :=
    invert_list (commandHeaders c fb) (u.base (R:=20) (K:=6)) ⟨room.heap,room.apart,room.release,room.live⟩ stack
  have bank := invert.bank_runs (u.extra (R:=20) (K:=6)) loop
  rw [Store.extend_base] at bank
  have both := Routine.seq_runs 0 (copyQueue.sound 0 ev).1 bank
  exact ⟨v.extend (u.extra (R:=20) (K:=6)),k,both.mono (by rw [show copyQueue.cost=1 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),⟨done_.heap,done_.apart,done_.release,done_.live⟩,ext,data⟩

def reset : Script26 := assign (.clear 7)
def startQueue : Program26 := .seq 0 (reset.code 0) (next.code 0)
def expand : Program26 := .seq 0 startQueue (.seq 0 writeQueue reorder)

theorem length_le_volume (changes : List Native.Change) :
    changes.length ≤ (changes.map volume).sum := by
  induction changes with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,volume]
    omega

theorem expand_runs (s : Bank) (room : Buffer A (core s) m frame) (ctx : Context c (mask m A) fb h s)
    (pos : 0<h) (src : InboxOn A c m (s.reg 21) changes) :
    let n := (changes.map volume).sum
    ∃t k,expand.Runs s t (228*n+25) (s.size+6*n) ∧ Buffer A (core t) k frame ∧
      Preserves m k ∧ Ready c (mask k A) fb (t.reg 16) (changes.map (Native.asCall h c.tag)) := by
  let u := s.put 7 .nil
  have ev : reset.exec s=some u := rfl
  obtain ⟨start_,guard_⟩ := next_ok u
  have init_ : startQueue.Runs s (moved u) 9 s.size :=
    (Routine.seq_runs 0 (reset.sound 0 ev).1 start_).mono le_rfl (max_le le_rfl le_rfl)
  have at_ : Context c (mask m A) fb h (moved u) := ⟨ctx.top,ctx.bottom,ctx.unit⟩
  obtain ⟨v,y,loop,mid,ext,stack⟩ := writeQueue_runs (calls:=[]) (moved u)
    ⟨room.heap,room.apart,room.release,room.live⟩ at_ pos guard_ src rfl
  rw [List.append_nil] at stack
  obtain ⟨t,k,order,finish,more,data⟩ := reorder_runs v mid stack
  rw [List.length_map] at order
  have full := Routine.seq_runs 0 init_ (Routine.seq_runs 0 loop order)
  have cap : v.size≤s.size+5*(changes.map volume).sum := loop.output_size
  have n := length_le_volume changes
  refine ⟨t,k,full.mono (by omega) ?_,finish,preserve ext more,data⟩
  change max _ (max (s.size+_) _)≤_
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
