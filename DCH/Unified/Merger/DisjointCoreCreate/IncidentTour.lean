module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def step : Micro := .seq (.write 7 6 0) (.read 7 1 7)
def loop := repeatWhileNeq 7 4 8 (step.toRoutine 8)

def Keep (s t : Mem) := t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2

theorem tour_runs (go : Tour s.heap a w vs) (site : s.reg 0 = .ptr i)
    (cur : s.reg 7 = w) (stop : s.reg 4 = .ptr a) :
    ∃ t, loop.Runs s t (5*vs.length+1) s.size ∧
      t.heap = applyAll s.heap (list i vs) ∧ Keep s t := by
  induction vs generalizing s w with
  | nil =>
    cases go
    exact ⟨_,whileNeq_done (cur.trans stop.symm),rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    cases go with
    | @step _ _ y read ne tail =>
      obtain ⟨r,lk,e⟩ := read
      let t : Mem := ⟨(s.put 7 y).reg,stamp s.heap v.addr i⟩
      have ev : step.exec s = some t := by
        simp +decide [step,Step.exec,Store.put,t,stamp,updField,cur,site,lk,e]
      have run : (step.toRoutine 8).Runs s t 3 s.size := (Step.sound _ _ ev).1
      have next_ : t.reg 7 = y := by simp [t,Store.put]
      obtain ⟨u,rest,hp,k⟩ := ih (tail.move (same _ _ _)) (s:=t) site next_ stop
      have neq : s.reg 7 ≠ s.reg 4 := by simp [cur,stop,ne]
      have sz := run.output_size
      exact ⟨_,(whileNeq_step neq run rest).mono (by simp;omega) (by omega),hp,k.1,k.2⟩

def load : Micro := .seqList [.read 0 1 2,.read 0 2 3,.read 0 3 4,.read 0 5 5,
  .read 3 4 3,.read 4 4 4,.read 4 1 6]

def loaded (s : Mem) (z : SiteData) (n w : Word) :=
  ((((s.put 2 n).put 3 (.ptr z.lo.vertex.addr)).put 4 (.ptr z.hi.vertex.addr)).put 5 (tag z)).put 6 w

theorem load_runs (a : Ready s.heap z u) (cur : s.reg 0 = .ptr z.addr)
    (read : Read s.heap z.hi.vertex.addr 1 w) :
    (load.toRoutine 8).Runs s (loaded s z u w) 13 s.size := by
  obtain ⟨r,k,n⟩ := a.next
  have row {j v} (e : Read s.heap z.addr j v) : r j = v := by
    obtain ⟨q,f,p⟩ := e
    rwa [Option.some.inj (k.symm.trans f)]
  obtain ⟨_,l,lo⟩ := a.left
  obtain ⟨_,h,hi⟩ := a.right
  obtain ⟨_,m,after_⟩ := read
  have ev : load.exec s = some (loaded s z u w) := by
    simp +decide [load,Step.seqList,Step.exec,Store.put,loaded,cur,k,n,row a.lo,row a.hi,
      row a.owner,l,h,lo,hi,m,after_]
    funext j;fin_cases j <;> rfl
  exact (Step.sound _ _ ev).1

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
