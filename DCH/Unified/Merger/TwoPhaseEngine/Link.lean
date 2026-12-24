module
public import DCH.Unified.Merger.TwoPhaseEngine.Ownership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete WindowQueue

/-- Padded input ports hold the extracted headers in historical order.
Field 9 is private to the worklist. Archive links in fields 0 and 1 survive. -/
def headerPorts : List (Fin 32) := List.ofFn fun i : Fin 24 => ⟨i.val + 5,by omega⟩

def link : List (Fin 32) → Splitter.Micro
  | [] => .seq (.clear 0) (.clear 1)
  | j::js => .seq (link js) (.ifEq j 0 .skip (.seq (.write j 9 1) (.copy j 1)))

def linkRoutine : Machine := embed ((link headerPorts).toRoutine 2)

def Loaded (s : Splitter.Mem) (js : List (Fin 32)) (ids : List ℕ) :=
  js.map s.reg = ids.map Word.ptr ++ List.replicate (js.length - ids.length) .nil

private theorem link_exec {s : Splitter.Mem} {js : List (Fin 32)} {ids : List ℕ}
    (ports : ∀ j ∈ js, 5 ≤ j.val) (load : Loaded s js ids)
    (nd : ids.Nodup) (live : ∀ i ∈ ids, i ∈ s.heap) :
    ∃ t, (link js).exec s = some t ∧ Linked s.heap t.heap ids ∧
      t.reg 0 = .nil ∧ t.reg 1 = front ids ∧ ∀ j : Fin 32, 5 ≤ j.val → t.reg j = s.reg j := by
  induction js generalizing ids with
  | nil =>
    cases ids with
    | cons => simp [Loaded] at load
    | nil =>
      refine ⟨_,rfl,⟨by constructor,nd,rfl,fun _ _ => rfl,by simp⟩,rfl,rfl,?_⟩
      intro j hj
      simp [Store.put,show j ≠ 0 by omega,show j ≠ 1 by omega]
  | cons j js ih =>
    have high := ports j List.mem_cons_self
    cases ids with
    | nil =>
      simp only [Loaded,List.map_cons,List.map_nil,List.length_nil,Nat.sub_zero,List.length_cons,
        List.nil_append,List.replicate_succ,List.cons.injEq] at load
      obtain ⟨u,run,log,nil,ptr,keep⟩ := ih (fun k m => ports k (.tail _ m)) (by simpa [Loaded] using load.2) nd live
      exact ⟨u,by simp [link,Step.exec,run,keep j high,load.1,nil],log,nil,ptr,keep⟩
    | cons i ids =>
      simp only [Loaded,List.map_cons,List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub,
        List.cons.injEq] at load
      obtain ⟨off,more⟩ := List.nodup_cons.mp nd
      obtain ⟨u,run,log,nil,ptr,keep⟩ := ih (fun k m => ports k (.tail _ m)) load.2 more (fun k m => live k (.tail _ m))
      have mem := live i List.mem_cons_self
      obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mem
      have rd := (log.away _ off).trans lk
      let v := {u with heap := updField u.heap (some i) 9 (front ids)}
      refine ⟨v.put 1 (.ptr i),?_,log.step off mem,?_,rfl,?_⟩
      · simp [link,Step.exec,run,keep j high,load.1,nil,rd,ptr,v,updField,Store.put]
      · exact nil
      intro k hk
      simp [v,Store.put,show k ≠ 1 by omega,keep k hk]

theorem linkRoutine_runs {s : State} {ids : List ℕ}
    (load : Loaded (low s) headerPorts ids) (nd : ids.Nodup) (live : ∀ i ∈ ids, i ∈ s.heap) :
    ∃ t, linkRoutine.Runs s t 123 s.size ∧ Linked s.heap t.heap ids ∧
      (low t).reg 1 = front ids ∧ saved t = saved s := by
  obtain ⟨u,ev,log,_,ptr,_⟩ := link_exec (by decide) load nd live
  have price : (link headerPorts).cost ≤ 123 ∧ (link headerPorts).allocs = 0 := by decide
  have go := (Step.sound _ 2 ev).1
  rw [price.2,Nat.add_zero] at go
  obtain ⟨t,run,out,bank⟩ := embed_runs go
  exact ⟨t,run.mono price.1 le_rfl,by change Linked _ (low t).heap _;rwa [out],
    by rw [out,ptr],bank⟩

end DCH.Unified.Merger.TwoPhaseEngine
