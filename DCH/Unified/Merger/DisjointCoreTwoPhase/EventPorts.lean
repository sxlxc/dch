module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventStream
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

def cell (i : Fin 35) : Fin R_core := Fin.castAdd spare i

namespace Emit

def source (i : Fin 10) := cell ⟨10+i.val, by omega⟩

def stage : Step R_tp 10 := .seqList [
  .copy (slot (source 0)) (port 0),
  .copy (slot (source 1)) (port 1),
  .copy (slot (source 2)) (port 2),
  .copy (slot (source 3)) (port 3),
  .copy (slot (source 4)) (port 4),
  .copy (slot (source 5)) (port 5),
  .copy (slot (source 6)) (port 6),
  .copy (slot (source 7)) (port 7),
  .copy (slot (source 8)) (port 8),
  .copy (slot (source 9)) (port 9)]

def ticket (s : State) (q : MergerBands.Update.Query) : Event :=
  ⟨s.heap.keys.sup Nat.succ,fun i => saved s (source i),q⟩

theorem stage_runs (s : State) (q : MergerBands.Update.Query) :
    ∃ t, (stage.toRoutine (port 27)).Runs s t 19 s.size ∧ saved t = saved s ∧
      t.heap = s.heap ∧ fresh (low t) q = ticket s q ∧
      (low t).reg 3 = saved s (source 3) ∧ (low t).reg 2 = saved s (source 2) := by
  let u := ((((((((((s.put (port 0) (saved s (source 0))).put (port 1) (saved s (source 1))).put (port 2) (saved s (source 2))).put (port 3) (saved s (source 3))).put (port 4) (saved s (source 4))).put (port 5) (saved s (source 5))).put (port 6) (saved s (source 6))).put (port 7) (saved s (source 7))).put (port 8) (saved s (source 8))).put (port 9) (saved s (source 9)))
  have ev : stage.exec s = some u := by
    simp [stage,Step.seqList,Step.exec,u,Store.put,apart]
    rfl
  refine ⟨u,(Step.sound _ _ ev).1,?_,rfl,?_,rfl,rfl⟩
  · funext i
    change u.reg (slot i) = s.reg (slot i)
    simp [u,Store.put,apart]
  unfold fresh ticket
  congr 1
  funext i;fin_cases i <;> rfl

def optional : Machine := .seq (port 27) (stage.toRoutine (port 27))
  (ifEq (port 2) (slot (arg 9)) (.skip _ _) routine)

def submit (e : Event) (xs : List Event) := if e.row 2 = .nil then xs else cons e xs

variable {s : State} {phy : Heap} {pool : Finset Point} {es : Entries} {xs : List Event}

theorem optional_runs (q : MergerBands.Update.Query)
    (head : saved s (source 3) = headE xs) (nil : saved s (arg 9) = .nil)
    (seq : DisjointCoreBack.LocalSearch.Stream s.heap phy pool es xs)
    (nd : (xs.map Event.slot).Nodup) (sub : Seed.Contains phy s.heap)
    (valid : (ticket s q).row 2 ≠ .nil →
      (∃ base, Valid base pool es (ticket s q)) ∧ Nonempty (Clipped phy (ticket s q))) :
    let ys := submit (ticket s q) xs
    ∃ t, optional.Runs s t 50 (s.size+1) ∧ saved t = saved s ∧
      (low t).reg 3 = headE ys ∧ DisjointCoreBack.LocalSearch.Stream t.heap phy pool es ys ∧
      (ys.map Event.slot).Nodup ∧ Seed.Contains s.heap t.heap ∧
      t.size + xs.length = s.size + ys.length := by
  obtain ⟨u,one,k,h,e,ptr,key⟩ := stage_runs s q
  have size : u.size = s.size := congrArg (fun h : Heap => h.keys.card) h
  have zero : u.reg (slot (arg 9)) = .nil := by change saved u _ = _;rw [k,nil]
  have eq : u.reg (port 2) = (ticket s q).row 2 := key
  dsimp only [submit]
  split
  · rename_i v
    have run := ifEq_true (Q:=routine) ((eq.trans v).trans zero.symm) (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs (port 27) one run).mono (by decide) (by omega),k,ptr.trans head,
      h.symm ▸ seq,nd,by rw [h];exact fun _ _ m => m,by rw [size]⟩
  rename_i v
  obtain ⟨a,b⟩ := valid v
  rw [← e] at a b
  obtain ⟨t,two,bank,out,_,post,uniq,inc,sz⟩ := routine_runs (s:=u) q (ptr.trans head)
    (h.symm ▸ seq) nd (h.symm ▸ sub) a b
  have diff : u.reg (port 2) ≠ u.reg (slot (arg 9)) := by rw [eq,zero];exact v
  have run := ifEq_false (P:=.skip _ _) diff two
  rw [e] at out post uniq sz
  rw [h] at inc
  exact ⟨t,(Routine.seq_runs (port 27) one run).mono le_rfl (by omega),
    bank.trans k,out,post,uniq,inc,by rw [size] at sz;exact sz⟩

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
