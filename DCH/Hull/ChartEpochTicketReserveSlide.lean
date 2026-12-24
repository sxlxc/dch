module

public import DCH.Hull.ChartEpochTicketReserveLinks
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

def slide (R : ℕ) : Steps R := ops
  [.read (head R) 6 (next R),.write (head R) 6 (prev R),
    .assignment (.copy (head R) (prev R)),.assignment (.copy (next R) (head R)),
    .read (head R) 7 (next R)]
def compact (R : ℕ) : Op R := .repeatWhile (.equal (next R) (null R)) (head R)
  ((slide R).code (head R))

def Ready (z a b : ℕ) (s : State R) (t : Host R) :=
  View z a b s t ∧ t.reg (next R)=marked s.heap (a-1)

def slid (t : Host R) (a : ℕ) (v : Row) (flag : Word) : Host R :=
  let regs := (((t.put (next R) (.ptr (a-1))).put (prev R) (.ptr a)).put
    (head R) (.ptr (a-1))).put (next R) flag
  {regs with heap:=t.heap.insert a (Function.update v 6 (t.reg (prev R)))}

theorem read_top (old : Shape z a b h k) :
    ∃v,k.lookup (a-1)=some v ∧ v 7=marked h (a-1) := by
  have low := old.low
  have edge := old.bound
  obtain ⟨v,rd,tag,_⟩ := old.links (a-1) (by omega) (by omega)
  exact ⟨v,rd,tag⟩

theorem slide_runs (old : View z (a+1) b s t)
    (floor : z<high s.heap) (gap : high s.heap≤a) :
    ∃u,((slide R).code (head R)).Runs t u 10 t.size ∧ Ready z a b s u := by
  have high_ : t.reg (head R)=.ptr a := old.hi
  have low : z<a := by omega
  obtain ⟨v,rd,_,link⟩ := old.shape.peek low (Nat.lt_succ_self _)
  let u := slid t a v (marked s.heap (a-1))
  have after_ : Shape z a b s.heap u.heap := by
    change Shape _ _ _ _ (t.heap.insert a (Function.update v 6 (t.reg (prev R))))
    rw [old.free];exact old.shape.pull floor gap rd
  obtain ⟨r,hit,tag⟩ := read_top after_
  change (t.heap.insert a (Function.update v 6 (t.reg (prev R)))).lookup (a-1)=some r at hit
  have exec : (slide R).exec t=some u := by
    unfold head at high_
    unfold prev at hit
    simp [slide,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,high_,rd,link,hit,tag,
      u,slid,Arena.head,Arena.prev,Arena.next]
  refine ⟨u,((slide R).sound _ exec).1,⟨after_,?_,?_,?_,?_⟩,Function.update_self ..⟩
  · intro i
    exact (Function.update_of_ne (port_ne i 2) ..).trans
      ((Function.update_of_ne (port_ne i 0) ..).trans
      ((Function.update_of_ne (port_ne i 1) ..).trans
      ((Function.update_of_ne (port_ne i 2) ..).trans (old.ports i))))
  · simp [u,slid,Store.put,head,next]
  · simp [u,slid,Store.put,prev,next,head,nextFree,show a<b from old.shape.bound]
  · simpa [u,slid,Store.put,null,prev,next,head] using old.nil_

theorem compact_runs (old : Ready z a b s t) (floor : z<high s.heap) :
    ∃u,(compact R).Runs t u (12*(a-high s.heap)+1) t.size ∧ View z (high s.heap) b s u := by
  induction a generalizing t with
  | zero => exact (Nat.not_lt_zero _ old.1.shape.low).elim
  | succ a ih =>
    have flag : t.reg (next R)=marked s.heap a := old.2
    have cap := old.1.shape.cap
    by_cases gap : high s.heap≤a
    · have yes : (Comparison.equal (next R) (null R)).target t=some true := by
        simp [Comparison.target,flag,old.1.nil_,marked,missing gap]
      obtain ⟨u,go,now⟩ := slide_runs old.1 floor gap
      obtain ⟨x,run,last⟩ := ih now
      have le := go.output_size
      exact ⟨x,(Routine.while_step yes go run).mono (by omega) (by omega),last⟩
    · have eq : a+1=high s.heap := by omega
      have current : View z (high s.heap) b s t := eq ▸ old.1
      have live : a∈s.heap := by
        have := current.shape.live_top
        rw [←eq] at this;exact this
      have no : (Comparison.equal (next R) (null R)).target t=some false := by
        simp [Comparison.target,flag,old.1.nil_,marked,live]
      have done_ : (compact R).Runs t t 1 t.size := Routine.while_done no
      exact ⟨t,done_.mono (by omega) le_rfl,current⟩

end DCH.PointerMachine.Reserve
