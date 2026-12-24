module

public import DCH.JoinDelete.LocatorBatch
import Mathlib.Tactic

/-! Maintain the number of points on a fork's visible level. One old
occurrence leaves and the guarded report contributes one per installed
shell. The scalar count is the second field of the forest header. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.HullCount
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical
abbrev Code := Script 10 9

def warm : Code := ops [.assignment (.copy 0 4),.read 9 2 5,.assignment (.constant 1 7),.assignment (.arithmetic .sub 5 7 5)]
def one : Fragment := .straight [.arithmetic .add 5 7 5,.read 4 1 4]
def loop := one.repeatUntil 4 3
def put : Code := .atom (.write 9 2 5)
def fixCount : Routine 10 9 := .seq 0 (warm.code 0) (.seq 0 ⟨loop.length,loop.first,loop.code⟩ (put.code 0))

private theorem scan (xs : List ℕ) (stop : Word) (m : Memory) (n : ℕ)
    (links : Links m.heap 1 xs stop) (away : ∀ i∈xs,Word.ptr i≠stop)
    (arg : m.regs 4=nextAt xs stop) (guard_ : m.regs 3=stop)
    (count : m.regs 5=.scalar n) (unit : m.regs 7=.scalar 1) :
    ∃ k, loop.Runs m k (5*xs.length+1) m.heap.keys.card ∧ k.heap=m.heap ∧ k.regs 5=.scalar (n+xs.length : ℕ) ∧
      ∀ j : Fin 10,j≠4 → j≠5 → k.regs j=m.regs j := by
  induction xs generalizing m n with
  | nil => exact ⟨m,(Fragment.empty _ _ _ m (arg.trans guard_.symm)).weaken (by simp) le_rfl,rfl,by simpa using count,fun _ _ _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨r,lk,next⟩ := fetch links.1
    change m.regs 4=.ptr i at arg
    let u : Memory := ⟨Function.update (Function.update m.regs 5 (.scalar (n+1 : ℕ))) 4 (nextAt xs stop),m.heap⟩
    have tick : runOps m [.arithmetic .add 5 7 5,.read 4 1 4]=some u := by
      simp [runOps,Op.apply,count,unit,arg,lk,next,u,Arithmetic.eval,Function.update]
    have body : one.Runs m u 3 m.heap.keys.card := by simpa [one,Op.allocations] using Fragment.straight_run tick
    obtain ⟨k,go,heap,value,keep⟩ := ih u (n+1) links.2 (fun x h => away x (.tail _ h)) (by simp [u]) guard_
      (by simp [u,Function.update]) unit
    have run := Fragment.again one 4 3 (by simp [arg,guard_,away i List.mem_cons_self]) body go
    refine ⟨k,run.weaken (by simp;omega) (by simp [u]),heap,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using value,?_⟩
    intro j n4 n5;exact (keep j n4 n5).trans (by simp [u,Function.update_of_ne n4,Function.update_of_ne n5])

theorem fixCount_runs (m : Local) (xs : List ℕ) (stop : Word) (node survivors : ℕ)
    (old : FingerTree.Code.read m.heap node 2=some (.scalar (survivors+1 : ℕ)))
    (links : Links m.heap 1 xs stop) (away : ∀ i∈xs,Word.ptr i≠stop)
    (arg : m.reg 0=nextAt xs stop) (guard_ : m.reg 3=stop) (root : m.reg 9=.ptr node) :
    ∃ n,fixCount.Runs m n (5*xs.length+12) m.size ∧
      n.heap=setField m.heap node 2 (.scalar (survivors+xs.length : ℕ)) ∧
      n.reg 0=m.reg 0 ∧ n.reg 3=stop ∧ n.reg 6=m.reg 6 ∧ n.reg 9=.ptr node := by
  obtain ⟨r,lk,val⟩ := fetch old
  let u := (((m.put 4 (m.reg 0)).put 5 (.scalar (survivors+1 : ℕ))).put 7 (.scalar 1)).put 5 (.scalar survivors)
  have init : warm.exec m=some u := by
    simp [warm,ops,Script.exec,Atom.exec,Assignment.eval,root,lk,val,u,Store.put,Function.update,Arithmetic.eval]
  obtain ⟨k,run,heap,value,keep⟩ := scan xs stop ⟨u.reg,u.heap⟩ survivors links away
    (by simp [u,Store.put,Function.update,arg]) guard_ (by simp [u,Store.put]) (by simp [u,Store.put,Function.update])
  let v : Local := ⟨k.regs,k.heap⟩
  let n : Local := ⟨v.reg,setField m.heap node 2 (.scalar (survivors+xs.length : ℕ))⟩
  have f9 : v.reg 9=.ptr node := (keep 9 (by decide) (by decide)).trans root
  change v.heap=m.heap at heap
  have end_ : put.exec v=some n := by
    simp [put,Script.exec,Atom.exec,f9,heap,show v.reg 5=_ from value,n,setField,lk]
  have counted : (⟨loop.length,loop.first,loop.code⟩ : Routine 10 9).Runs u v (5*xs.length+1) m.size := ⟨loop.last,loop.halt,run⟩
  refine ⟨n,(Routine.seq_runs 0 (warm.sound 0 init).1 (Routine.seq_runs 0 counted (put.sound 0 end_).1)).mono ?_ ?_,rfl,
    keep 0 (by decide) (by decide),(keep 3 (by decide) (by decide)).trans guard_,keep 6 (by decide) (by decide),f9⟩
  · change 8+1+(5*xs.length+1+1+1)≤_;omega
  · have same : v.size=m.size := congrArg (fun h : Storage => h.keys.card) heap
    change max m.size (max m.size v.size)≤_;simp [same]

end DCH.JoinDelete.Physical.HullCount
