module

public import DCH.Hull.ChartGroupWriterChunks
import Mathlib.Tactic

/-! Reverse the report headers while sharing their endpoint records and arc stacks. -/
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


/-- A header stores the successor and three payload words. Only the
successor changes when reversing either of the two journal lists. -/
structure Headers (A : Finset ℕ) {α : Type} (L : Rows 6 → Word → List α → Prop) where
  body : Rows 6 → Word → Word → Word → α → Prop
  nil : ∀{m w},L m w [] ↔ w=.nil
  cons : ∀{m w x xs},L m w (x::xs) ↔ ∃i v,w=.ptr i ∧ (mask m A).lookup i=some v ∧
    body m (v 1) (v 2) (v 3) x ∧ L m (v 0) xs
  stable : ∀{m k a b i x},body m a b i x → Preserves m k → body k a b i x
  more : ∀{m k w xs},L m w xs → Preserves m k → L k w xs

variable {α : Type} {L : Rows 6 → Word → List α → Prop} {rs ts : List α}

def checkMore : Script20 := .seq (assign (.clear 6))
  (.branch (.equal 19 6) (assign (.constant 1 9)) (assign (.clear 9)))
def again : Comparison 20 := .equal 9 6

def markedMore (s : Machine) := (s.put 6 .nil).put 9 (Slot.Batch.bit (s.reg 19) .nil)

theorem checkMore_exec (s : Machine) : checkMore.exec s=some (markedMore s) := by
  by_cases eq : s.reg 19=.nil <;>
    simp [checkMore,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
      Slot.Batch.bit,markedMore,eq]

theorem again_test (s : Machine) :
    again.target (markedMore s)=some (decide ((markedMore s).reg 19≠.nil)) := by
  by_cases eq : s.reg 19=.nil <;>
    simp [again,Comparison.target,Store.put,Slot.Batch.bit,markedMore,eq]

def readReport : Script20 := ops [.assignment (.copy 16 0),.read 19 1 1,
  .read 19 2 2,.read 19 3 3,.read 19 0 19]

def flipOne : Routine20 := .seq 0 (readReport.code 0) (.seq 0 putRow (checkMore.code 0))
def flipLoop : Routine20 := .repeatWhile again 0 flipOne

theorem flipOne_runs (spec : Headers A L) (s : Machine) (room : Buffer A s.base m frame) {r : α}
    (read_ : L m (s.reg 19) (r::rs)) (out : L m (s.reg 16) ts) :
    ∃t k,flipOne.Runs s t 35 (s.size+1) ∧ Buffer A t.base k frame ∧ Preserves m k ∧
      again.target t=some (decide (t.reg 19≠.nil)) ∧
      L k (t.reg 19) rs ∧ L k (t.reg 16) (r::ts) := by
  obtain ⟨i,v,ptr,rd,info,tail⟩ := spec.cons.mp read_
  let u := ((((s.put 0 (s.reg 16)).put 1 (v 1)).put 2 (v 2)).put 3 (v 3)).put 19 (v 0)
  have hit : s.heap.lookup i=some v := room.fixed rd
  have ev : readReport.exec s=some u := by
    simp [readReport,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,hit,u]
  obtain ⟨t,k,run,end_,ext,save⟩ :=
    putRow_runs u ⟨room.heap,room.apart,room.release,room.live⟩
  obtain ⟨a,w,head,lk,next,data,lo,hi⟩ := save.row
  have full := Routine.seq_runs 0 (readReport.sound 0 ev).1
    (Routine.seq_runs 0 run (checkMore.sound 0 (checkMore_exec t)).1)
  refine ⟨_,k,full.mono le_rfl (max_le (Nat.le_add_right ..) (max_le le_rfl run.output_size)),
    ⟨end_.heap,end_.apart,end_.release,end_.live⟩,ext,again_test _,?_,spec.cons.mpr ⟨a,w,head,lk,?_,?_⟩⟩
  · change L _ (t.reg 19) _
    rw [save.source];exact spec.more tail ext
  · rw [data,lo,hi];exact spec.stable info ext
  · rw [next];exact spec.more out ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
