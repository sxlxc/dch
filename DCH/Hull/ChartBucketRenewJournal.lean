module

public import DCH.Hull.ChartBucketRenewPublish
import Mathlib.Tactic

/-! Invoke the publication handler from the two argument ports of a
loaded journal command. The extra registers beyond the program are
untouched, including the cursor for the next command. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

abbrev Work (K : ℕ) := Memory (width+K) 6

def operand (K : ℕ) (i : Fin 7) := Fin.castAdd K (high i)
def embed (K : ℕ) : Fin width ↪ Fin (9+(width+K)) :=
  ⟨fun i => slot (Fin.castAdd K i),by
    intro i j eq
    have := congrArg Fin.val eq
    simp [slot] at this
    exact Fin.ext this⟩

def route (K : ℕ) : Script (9+(width+K)) 6 := ops [
  .assignment (.copy (port 3) (embed K (high 3))),
  .assignment (.copy (port 4) (embed K (high 0)))]

def invoke (K : ℕ) (p : Prog) := Routine.seq (port 0) ((route K).code (port 0))
  (RegisterMap.program p (embed K))

def launch (s : Work K) :=
  (s.put (embed K (high 3)) (s.reg (port 3))).put
    (embed K (high 0)) (s.reg (port 4))

def localStore (s : Work K) := RegisterMap.gather (embed K) s

theorem outside (i : Fin width) (j : Fin 9) : embed K i≠port j := slot_ne _ _
theorem saved (i : Fin width) (j : Fin K) : embed K i≠slot (Fin.natAdd width j) := by
  intro eq
  have := congrArg Fin.val eq
  simp [embed,slot] at this
  omega

theorem separated (i : Fin 7) (j : Fin K) : operand K i≠Fin.natAdd width j :=
  fun eq => saved (high i) j (congrArg slot eq)

theorem routed (s : Work K) :
    let v := localStore (launch s)
    v.reg (high 0)=s.reg (port 4) ∧ v.reg (high 3)=s.reg (port 3) ∧
    v.reg (high 1)=s.extra (operand K 1) ∧ v.reg (high 2)=s.extra (operand K 2) := by
  change (launch s).reg (embed K (high 0))=_ ∧ (launch s).reg (embed K (high 3))=_ ∧
    (launch s).reg (embed K (high 1))=s.reg (embed K (high 1)) ∧
    (launch s).reg (embed K (high 2))=s.reg (embed K (high 2))
  simp [launch,Store.put]

structure Preserved (s t : Work K) : Prop where
  public_ : ∀i : Fin 9,t.reg (port i)=s.reg (port i)
  caller : ∀i : Fin K,t.extra (Fin.natAdd width i)=s.extra (Fin.natAdd width i)

theorem invoke_runs (s : Work K) {p : Prog} {u : Mem} {time peak : ℕ}
    (run : p.Runs (localStore (launch s)) u time peak) :
    ∃t,(invoke K p).Runs s t (time+5) peak ∧ localStore t=u ∧ Preserved s t := by
  have begin_ : (route K).exec s=some (launch s) := by
    simp [route,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,launch,
      Function.update_of_ne (Ne.symm (outside _ _))]
  let w := launch s
  let t := RegisterMap.store (embed K) w.reg u
  have call := RegisterMap.runs p (embed K) w.reg run
  unfold localStore at call
  rw [show launch s=w from rfl,RegisterMap.store_gather] at call
  have both := Routine.seq_runs (port 0) ((route K).sound (port 0) begin_).1 call
  have size : s.size≤peak := run.input_size
  refine ⟨t,both.mono ?_ (by omega),RegisterMap.gather_store (embed K) w.reg u,?_,?_⟩
  · change 4+1+time≤time+5
    omega
  · intro i
    have out : t.reg (port i)=w.reg (port i) :=
      RegisterMap.outside (embed K) w.reg u.reg (fun j => outside _ _)
    rw [out];simp [w,launch,Store.put,Function.update_of_ne (Ne.symm (outside _ _))]
  · intro i
    change t.reg (slot (Fin.natAdd width i))=s.reg (slot (Fin.natAdd width i))
    have out : t.reg (slot (Fin.natAdd width i))=w.reg (slot (Fin.natAdd width i)) :=
      RegisterMap.outside (embed K) w.reg u.reg (fun j => saved _ _)
    rw [out];simp [w,launch,Store.put,Function.update_of_ne (Ne.symm (saved _ _))]

def program (K : ℕ) := invoke K publish

def duration (N M : ℕ) (c : Config) (idx : Epoch) (rs : List Report) (time : ℕ) :=
  work N M c idx rs+18+time+5

set_option maxRecDepth 4096 in
theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Work K) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m idx q fb) (ready : Stream.Stable c own m idx fb (s.extra (operand K 2)))
    (ptr : s.extra (operand K 1)=c.root) (gone : Packet.LineStack c q (s.reg (port 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (port 4)) rs)
    (logical : Stream.Legal c idx ids ticket rs) (ok : Available c idx rs) :
    ∃t b e time after,(program K).Runs s t (duration N M c idx rs time)
        (maximum c idx own m ids rs+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧ Preserved s t ∧
      t.extra (operand K 2)=s.extra (operand K 2) ∧
      Published N M c idx q fb ids ticket rs own after m b e (localStore t) time (s.reg (port 4)) := by
  obtain ⟨reports,lines,node,nav⟩ := routed s
  rw [←reports] at born
  rw [←lines] at gone
  rw [←nav] at ready
  obtain ⟨u,b,e,time,after,run,eq,apart,side,done⟩ :=
    publish_runs limit compareTime large (localStore (launch s)) union dis old ready
      (node.trans ptr) gone born logical ok
  obtain ⟨t,go,gathered,kept⟩ := invoke_runs s run
  refine ⟨t,b,e,time,after,go,?_,apart,kept,?_,?_⟩
  · change (localStore t).heap=_
    rw [gathered];exact eq
  · change (localStore t).reg (high 2)=_
    rw [gathered];exact side.trans nav
  · rw [gathered,←reports];exact done

end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter
