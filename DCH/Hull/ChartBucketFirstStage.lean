module

public import DCH.Hull.ChartBucketFirstDirectory
import Mathlib.Tactic

/-! Load the two historical keys directly from the first publication
packet. The retirement pointer and report cursor survive in distinct
registers. The output satisfies the native installer's full input ABI. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open DCH.Primal.Physical.ChartIndex.Buckets.Stream (Mem pin oldLines)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {c : Config} {epoch : Epoch} {r : Report} {q : Rows 6} {fb : Row} {m : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ}

def entry : Stream.Code := ops [.assignment (.copy (pin 3) (Stream.high 3)),
  .read (Stream.high 0) 2 (pin 1),.read (Stream.high 0) 3 (pin 15)]
def finish : Stream.Code := ops [.assignment (.copy (pin 0) (Stream.high 1)),
  .assignment (.copy (pin 1) (Stream.high 2)),.assignment (.copy (Stream.high 3) (pin 3))]

def ports : Fin 47 ↪ Fin (Stream.R+5) := ⟨pin,by
  intro i j eq
  have val := congrArg Fin.val eq
  change Sentinels.Symbolic.RecordKeys.PageKeyMachine.Width+i.val=
    Sentinels.Symbolic.RecordKeys.PageKeyMachine.Width+j.val at val
  exact Fin.ext (Nat.add_left_cancel val)⟩

def stage : Stream.Prog := .seq (Stream.high 4) (entry.code (Stream.high 4)) (.seq (Stream.high 4)
  (RegisterMap.program program ports) (finish.code (Stream.high 4)))

structure Staged (c : Config) (epoch : Epoch) (r : Report) (q : Rows 6) (fb : Row)
    (s t : Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) : Prop where
  root : t.reg (Stream.high 1)=post.root
  current : Archive post t.heap b (Stream.inserted post epoch [r]) q' fb
  stable : Stream.Stable post t.heap b (Stream.inserted post epoch [r]) fb (t.reg (Stream.high 2))
  next : Continuation c post q q' fb
  previous : Preserves s.heap t.heap
  cursor : t.reg (Stream.high 0)=s.reg (Stream.high 0)
  lines : oldLines t=oldLines s
  space : post.space t.heap b≤c.space s.heap m+92
  paid : 41439+post.potential b (Stream.inserted post epoch [r])≤c.potential m epoch+41439

theorem stage_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r]) (born : Stream.Input c q fb ticket (s.reg (Stream.high 0)) [r]) :
    ∃t post b q',stage.Runs s t 41439 (s.size+86) ∧ Staged c epoch r q fb s t m post b q' := by
  obtain ⟨z,row,arg,rd,⟨i,j,lo,hi,lower,upper⟩,_⟩ := born
  let w := ((s.put (Stream.high 3) (s.reg (pin 3))).put (pin 1) (.ptr i)).put (pin 15) (.ptr j)
  have init : entry.exec s=some w := by
    simp [entry,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,pin,arg,old.reads _ _ rd,lo,hi,w]
  let a := RegisterMap.gather ports w
  have arg₁ : w.reg (pin 1)=.ptr i := by simp [w,Store.put,pin,Packet.pin,Sentinels.Symbolic.RecordKeys.NavigationRoute.port]
  have arg₂ : w.reg (pin 15)=.ptr j := by simp [w,Store.put]
  obtain ⟨v,post,b,q',run,done⟩ := program_runs a old empty blank logical arg₁ arg₂ lower upper
  let u := RegisterMap.store ports w.reg v
  have build : (RegisterMap.program program ports).Runs w u 41425 (s.size+86) := by
    have call := RegisterMap.runs program ports w.reg run
    unfold a at call
    rw [RegisterMap.store_gather] at call
    exact call
  have in_ (j) : u.reg (pin j)=v.reg j := RegisterMap.inside ports w.reg v.reg j
  have out (j) : u.reg (Stream.high j)=w.reg (Stream.high j) := by
    apply RegisterMap.outside
    exact fun i => Stream.ne_high _ _
  let t := ((u.put (Stream.high 1) (u.reg (pin 0))).put (Stream.high 2) (u.reg (pin 1))).put (pin 3) (u.reg (Stream.high 3))
  have last : finish.exec u=some t := by
    simp [finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,pin,t]
  have all_ := Routine.seq_runs (Stream.high 4) (entry.sound (Stream.high 4) init).1
    (Routine.seq_runs (Stream.high 4) build (finish.sound (Stream.high 4) last).1)
  have size : u.size≤s.size+86 := build.output_size
  have nav : t.reg (Stream.high 2)=v.reg 1 := by simpa [t,Store.put,pin] using in_ 1
  have cursor : t.reg (Stream.high 0)=s.reg (Stream.high 0) := by simpa [t,Store.put,pin,w] using out 0
  have lines : oldLines t=oldLines s := by simpa [oldLines,t,Store.put,pin,w] using out 3
  refine ⟨t,post,b,q',all_.mono (by decide) (by omega),?_,done.current,?_,done.next,
    done.previous,cursor,lines,done.space,?_⟩
  · simpa [t,Store.put,pin] using (in_ 0).trans done.root
  · rw [nav];exact done.stable
  · have := done.paid;omega

end DCH.Primal.Physical.ChartIndex.Buckets.First
