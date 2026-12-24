module

public import DCH.Parametric.SecondaryCount
import Mathlib.Tactic

/-! After deletion the page retains its history until twice the surviving
population reaches it. The comparison uses the old header and the count
of the actual input list. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine Merger.Physical.BridgeCode Incremental
open Incremental.ResidentBase (Image)
open scoped Classical

def resetCount (n live : ℕ) := if 2*live≤n then live else n
def censusOpen : Code := ops [.read 0 1 3,.read 3 2 4,.read 3 4 5,.assignment (.clear 6),.assignment (.constant 0 7),.assignment (.constant 1 8)]
def censusFinish : Code := .seq (assign (.arithmetic .add 7 7 9)) (.branch (.less 5 9) .skip (.atom (.write 3 4 7)))
def census := Routine.seq 6 (censusOpen.code 6) (.seq 6 count (censusFinish.code 6))

def refreshed (s : Mem) (a : ℕ) (row : Fin 6→Word) (n live : ℕ) : Mem :=
  ⟨(s.put 9 (.scalar ((live : ℝ)+live))).reg,if 2*live≤n then s.heap.insert a (Function.update row 4 (.scalar live)) else s.heap⟩

theorem finish_exec {s : Mem} {a row n live} (ptr : s.reg 3=.ptr a) (lk : s.heap.lookup a=some row)
    (old : s.reg 5=.scalar (n : ℕ)) (actual : s.reg 7=.scalar (live : ℕ)) :
    censusFinish.exec s=some (refreshed s a row n live) := by
  by_cases due : 2*live≤n
  · have cmp : ¬(n : ℝ)<live+live := by exact_mod_cast (show ¬n<live+live by omega)
    simp [censusFinish,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Arithmetic.eval,Store.put,
      refreshed,ptr,lk,old,actual,due,cmp]
  · have cmp : (n : ℝ)<live+live := by exact_mod_cast (show n<live+live by omega)
    simp [censusFinish,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Arithmetic.eval,Store.put,
      refreshed,old,actual,due,cmp]

theorem census_runs {s : Mem} {r a v n} (rep : At s.heap r a v n) (handle : s.reg 0=.ptr r) :
    ∃ t,census.Runs s t (19+3*v.points.card) s.size ∧ At t.heap r a v (resetCount n v.points.card) ∧
      t.reg 0=.ptr r ∧ t.heap.keys=s.heap.keys ∧ (∀i,i≠a → t.heap.lookup i=s.heap.lookup i) ∧
      ∀row,s.heap.lookup a=some row → t.heap.lookup a=some (Function.update row 4 (.scalar (resetCount n v.points.card))) := by
  obtain ⟨page,rd,link,contact⟩ := rep.ports
  obtain ⟨row,lk,rt,hd,list,history⟩ := rep.header
  let b := (((((s.put 3 (.ptr a)).put 4 v.list).put 5 (.scalar n)).put 6 .nil).put 7 (.scalar 0)).put 8 (.scalar 1)
  have start : censusOpen.exec s=some b := by
    simp [censusOpen,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,handle,rd,link,lk,list,history]
  obtain ⟨z,walk,heap,number,regs⟩ := count_runs b v.inputs 0 rep.state.input.cells rfl rfl (by simp [b,Store.put]) rfl
  have card : v.points.card=v.inputs.length := ResidentBase.points_card rep.state.input
  have now : z.reg 7=.scalar v.points.card := by simpa only [Nat.zero_add,card] using number
  have record : z.heap.lookup a=some row := heap ▸ lk
  have adr : z.reg 3=.ptr a := regs 3 (by decide) (by decide)
  have old : z.reg 5=.scalar n := regs 5 (by decide) (by decide)
  let t := refreshed z a row n v.points.card
  have finish_ := (censusFinish.sound 6 (finish_exec adr record old now)).1
  have all_ := Routine.seq_runs 6 (censusOpen.sound 6 start).1 (Routine.seq_runs 6 walk finish_)
  have same {i} (ne : i≠a) : t.heap.lookup i=s.heap.lookup i := by
    by_cases due : 2*v.points.card≤n <;> simp [t,refreshed,due,Finmap.lookup_insert_of_ne _ ne,heap,b,Store.put]
  have header : t.heap.lookup a=some (Function.update row 4 (.scalar (resetCount n v.points.card))) := by
    by_cases due : 2*v.points.card≤n
    · simp [t,refreshed,resetCount,due]
    · simp only [t,refreshed,due,ite_false,record,resetCount,Option.some.injEq]
      rw [←history,Function.update_eq_self]
  have keys : t.heap.keys=s.heap.keys := by
    by_cases due : 2*v.points.card≤n
    · simp only [t,refreshed,due,ite_true];ext i;simp only [Finmap.mem_keys,Finmap.mem_insert]
      rw [heap];exact or_iff_right_of_imp (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some lk)
    · simp only [t,refreshed,due,ite_false,heap];rfl
  have small : v.points.card≤resetCount n v.points.card := by unfold resetCount;split <;> first | rfl | exact rep.count
  refine ⟨t,all_.mono (by change 12+1+((3*v.inputs.length+1)+1+4)≤_;omega) (by change max s.size (max s.size z.size)≤_;simp [heap,b,Store.size,Store.put]),
    ⟨⟨_,(same rep.distinct).trans rd,link,contact⟩,⟨_,header,by simp [Header,rt,hd,list]⟩,
      rep.state.mono (fun i hi => same (fun eq => rep.header_external (eq ▸ hi))),rep.distinct,rep.resident_external,rep.header_external,small⟩,
    (regs 0 (by decide) (by decide)).trans handle,keys,fun _ ne => same ne,?_⟩
  intro other hit;cases Option.some.inj (hit.symm.trans lk);exact header

end DCH.Parametric.SecondaryHeader
