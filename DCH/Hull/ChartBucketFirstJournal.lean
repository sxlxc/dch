module

public import DCH.Hull.ChartBucketFirstFrame
public import DCH.Hull.ChartEpochCommands
import Mathlib.Tactic

/-! Enter the first publication through the actual journal command
ports. Fields two and three of the command carry the retirement and
report cursors. Leave the journal address, next command cursor and
the other caller registers intact. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First.JournalAdapter
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys (Row)
open Growth.Epoch (slot slot_ne port_diff)
open Growth.Epoch.Journal (Driver)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev width := Stream.R+5
abbrev Work (K : ℕ) := Memory (width+K) 6

variable {K : ℕ} {c : Config} {epoch : Epoch} {q own frame : Rows 6} {fb : Row} {m : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ} {N : ℕ} {r : Report}

def embed (K : ℕ) : Fin width ↪ Fin (9+(width+K)) :=
  ⟨fun i => slot (Fin.castAdd K i),by
    intro i j eq
    have := congrArg Fin.val eq
    simp [slot] at this
    exact Fin.ext this⟩

def route (K : ℕ) : Script (9+(width+K)) 6 := ops [
  .assignment (.copy (port 3) (embed K (Stream.pin 3))),
  .assignment (.copy (port 4) (embed K (Stream.high 0)))]

def program (K : ℕ) := Routine.seq (port 0) ((route K).code (port 0))
  (RegisterMap.program publish (embed K))

def launch (s : Work K) :=
  (s.put (embed K (Stream.pin 3)) (s.reg (port 3))).put
    (embed K (Stream.high 0)) (s.reg (port 4))

def localStore (s : Work K) := RegisterMap.gather (embed K) s

theorem outside (i : Fin width) (j : Fin 9) : embed K i≠port j := slot_ne _ _
theorem saved (i : Fin width) (j : Fin K) : embed K i≠slot (Fin.natAdd width j) := by
  intro eq
  have := congrArg Fin.val eq
  simp [embed,slot] at this
  omega

structure Delivered (N : ℕ) (c : Config) (epoch : Epoch) (r : Report) (q frame : Rows 6)
    (fb : Row) (ids : List ℕ) (ticket : Point→ℕ) (s t : Work K) (m : Fleet) (post : Config)
    (b : Fleet) (q' : Rows 6) (k : ℕ) : Prop where
  done : Published N c epoch r (q ∪ frame) fb ids ticket (localStore (launch s))
    (localStore t) m post b q' k
  public_ : ∀i : Fin 9,t.reg (port i)=s.reg (port i)
  caller : ∀i : Fin K,t.extra (Fin.natAdd width i)=s.extra (Fin.natAdd width i)

theorem program_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (s : Work K) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch q fb) (large : 256≤c.exponent)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r])
    (gone : Packet.LineStack c q (s.reg (port 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (port 4)) [r]) :
    ∃t post b q' k after,
      (program K).Runs s t (k+5) (Stream.maximum c own m ids [r]+92+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Delivered N c epoch r q frame fb ids ticket s t m post b q' k := by
  have begin_ : (route K).exec s=some (launch s) := by
    simp [route,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,launch,
      Function.update_of_ne (Ne.symm (outside _ _))]
  let w := launch s
  let v := localStore w
  have ptr : Stream.oldLines v=s.reg (port 3) := by
    change w.reg (embed K (Stream.pin 3))=_
    have ne : embed K (Stream.pin 3)≠embed K (Stream.high 0) :=
      (embed K).injective.ne (Stream.ne_high _ _)
    simp [w,launch,Store.put,Function.update_of_ne ne]
  have packet : v.reg (Stream.high 0)=s.reg (port 4) := by
    change w.reg (embed K (Stream.high 0))=_
    simp [w,launch,Store.put]
  rw [←ptr] at gone
  rw [←packet] at born
  obtain ⟨u,post,b,q',k,after,run,eq,apart,done⟩ :=
    framed_runs limit v union dis old large empty blank logical gone born
  let t := RegisterMap.store (embed K) w.reg u
  have call := RegisterMap.runs publish (embed K) w.reg run
  unfold v localStore at call
  rw [RegisterMap.store_gather] at call
  have both := Routine.seq_runs (port 0) ((route K).sound (port 0) begin_).1 call
  have size : s.size≤Stream.maximum c own m ids [r]+92+frame.keys.card := run.input_size
  refine ⟨t,post,b,q',k,after,both.mono ?_ (by omega),eq,apart,?_,?_,?_⟩
  · change 4+1+k≤k+5
    omega
  · have gathered : localStore t=u := RegisterMap.gather_store (embed K) w.reg u
    rw [gathered];exact done
  · intro i
    have out : t.reg (port i)=w.reg (port i) :=
      RegisterMap.outside (embed K) w.reg u.reg (fun j => outside _ _)
    rw [out];simp [w,launch,Store.put,Function.update_of_ne (Ne.symm (outside _ _))]
  · intro i
    change t.reg (slot (Fin.natAdd width i))=s.reg (slot (Fin.natAdd width i))
    have out : t.reg (slot (Fin.natAdd width i))=w.reg (slot (Fin.natAdd width i)) :=
      RegisterMap.outside (embed K) w.reg u.reg (fun j => saved _ _)
    rw [out];simp [w,launch,Store.put,Function.update_of_ne (Ne.symm (saved _ _))]

end DCH.Primal.Physical.ChartIndex.Buckets.First.JournalAdapter
