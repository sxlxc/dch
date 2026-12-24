module

public import DCH.Hull.ChartSlotSplice
import Mathlib.Tactic

/-! Allocate one previously unissued slot and thread it immediately
onto the epoch release list. The initial null count means zero. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

def blank (n : ℕ) (release : Word) : Row := ![.nil,.scalar n,.nil,.nil,.nil,release]

def setup : Text := .seq (.branch (.equal 1 7) (assign (.constant 0 1)) .skip)
  (ops [.write 5 1 1,.write 5 5 2,.assignment (.copy 5 2),.assignment (.copy 1 6),
    .assignment (.constant 1 8),.assignment (.arithmetic .add 1 8 1)])

def fresh : Code := .seq 7 (Arena.blankPtr (R:=5) (F:=4) 5) (setup.code 7)

def address (s : Mem) := s.heap.keys.sup Nat.succ

def grown (s : Mem) (n : ℕ) : Mem :=
  let i := address s
  let reg := Function.update s.reg 5 (.ptr i)
  let put := Function.update (Function.update (Function.update reg 2 (.ptr i))
    6 (.scalar n)) 8 (.scalar 1)
  ⟨Function.update put 1 (.scalar (n+1 : ℕ)),s.heap.insert i (blank n (s.reg 2))⟩

theorem fresh_runs (s : Mem) {n : ℕ} (count : Header.Count (s.reg 1) n)
    (zero : s.reg 7=.nil) :
    fresh.Runs s (grown s n) 17 (s.size+1) ∧ address s∉s.heap := by
  let i := address s
  let t : Mem := ⟨Function.update s.reg 5 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  have ok : (Arena.blankPtr (R:=5) (F:=4) 5).Runs s t 1 (s.size+1) := Arena.blankPtr_runs s 5
  have stamp (q : ℕ) : Function.update (Function.update (fun _ : Fin 6 => Word.nil) 1
      (.scalar q)) 5 (s.reg 2)=blank q (s.reg 2) := by
    funext f;fin_cases f <;> rfl
  have ev : setup.exec t=some (grown s n) := by
    rcases count with ⟨rfl,no⟩|yes
    · simp [setup,ops,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
        Comparison.target,Store.put,grown,t,i,no,zero,←stamp,
        Function.update_comm (show (1:Fin 9)≠2 by decide),
        Function.update_comm (show (1:Fin 9)≠6 by decide),
        Function.update_comm (show (1:Fin 9)≠8 by decide)]
    · simp [setup,ops,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
        Comparison.target,Store.put,grown,t,i,yes,zero,←stamp]
  exact ⟨(Routine.seq_runs 7 ok ((setup.sound 7 ev).1)).mono le_rfl
    (max_le le_rfl ok.output_size),
    fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)⟩

def pop : Text := ops [.assignment (.copy 0 5),.read 5 0 0,.read 5 1 6]

def take : Code := .branch (.equal 0 7) fresh (pop.code 7)

variable {h : ℕ} {d : Table h} {m frame : Rows 6} {r : Route h} {xs : List (Route h)}

theorem issue_runs (s : Mem) (nil : s.reg 0=.nil)
    (count : Header.Count (s.reg 1) d.next) (zero : s.reg 7=.nil) :
    take.Runs s (grown s d.next) 18 (s.size+1) ∧ address s∉s.heap := by
  have flag : (Comparison.equal 0 7).target s=some true := by simp [Comparison.target,nil,zero]
  obtain ⟨run,free⟩ := fresh_runs s count zero
  exact ⟨(Routine.branch_runs (Q:=pop.code 7) flag run).mono le_rfl
    (max_le (Nat.le_succ _) le_rfl),free⟩

theorem pop_runs (s : Mem) (eq : s.heap=m ∪ frame)
    (valid : d.Valid m) (chain : Chain d.addr m (r::xs)) (used : d.Known r)
    (head : s.reg 0=first d.addr (r::xs)) (zero : s.reg 7=.nil) :
    ∃t,take.Runs s t 7 s.size ∧ t.heap=s.heap ∧
      t.reg 0=first d.addr xs ∧ t.reg 1=s.reg 1 ∧ t.reg 2=s.reg 2 ∧
      t.reg 5=.ptr (d.addr r) ∧ t.reg 6=.scalar (serial r) ∧ t.reg 3=s.reg 3 ∧ t.reg 4=s.reg 4 := by
  obtain ⟨row,rd,next⟩ := chain.1
  obtain ⟨v,rd',code⟩ := valid.read r used
  cases Option.some.inj (rd'.symm.trans rd)
  have read_ : s.heap.lookup (d.addr r)=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd'),rd']
  let t := ((s.put 5 (.ptr (d.addr r))).put 0 (first d.addr xs)).put 6 (.scalar (serial r))
  have flag : (Comparison.equal 0 7).target s=some false := by simp [Comparison.target,head,first,zero]
  have ev : pop.exec s=some t := by
    simp [pop,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,head,first,read_,next,code]
  have run := Routine.branch_runs (P:=fresh) flag ((pop.sound 7 ev).1)
  exact ⟨t,run.mono le_rfl (max_le le_rfl le_rfl),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
