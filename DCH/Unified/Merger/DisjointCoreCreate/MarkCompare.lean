module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkRead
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

namespace Mark

def prepare : Micro := .seqList [.copy 0 4,.copy 1 6,.ifEq 2 3 (.read 1 0 5) (.read 1 1 5)]
def comparePoint : TieBookWrapper.Code := .seq 8 (prepare.toRoutine 8) (Cuts.test.toRoutine 8)
def probeEnd (flag : Bool) (c : Cut) := if flag then c.right else c.left

variable {s : Mem} {v : Loc} {vs : List Loc} {c : Cut} {cs : List Cut} {flag : Bool}

theorem compare_runs (a : At s flag (v::vs) (c::cs)) :
    ∃ t, comparePoint.Runs s t 32 s.size ∧ t.heap = s.heap ∧ t.reg 0 = first vs ∧
      t.reg 1 = .ptr c.addr ∧ t.reg 2 = s.reg 2 ∧ t.reg 3 = .nil ∧ t.reg 4 = .ptr v.addr ∧
      t.reg 6 = if v.point = (probeEnd flag c).point then .nil else .ptr c.addr := by
  obtain ⟨q,rd,l,b,_⟩ := a.rows.1
  have head : s.reg 0 = .ptr v.addr := a.head
  have ptr : s.reg 1 = .ptr c.addr := a.cut
  let u := ((s.put 4 (.ptr v.addr)).put 6 (.ptr c.addr)).put 5 (.ptr (probeEnd flag c).cache)
  have ev : prepare.exec s = some u := by
    have eq := a.state
    cases flag <;> simp +decide [prepare,Step.seqList,Step.exec,Store.put,u,head,ptr,rd,l,b,
      eq,a.nil,probeEnd]
  have row := a.tags.cuts c List.mem_cons_self
  obtain ⟨t,go,f,n,_,e⟩ := Cuts.test_runs (s:=u) (v:=v) (vs:=vs) (p:=(probeEnd flag c).point)
    (a.tags.src a.src) head (a:=(probeEnd flag c).cache) rfl (by cases flag;exact row.1;exact row.2)
  exact ⟨_,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono (by decide) (max_le le_rfl le_rfl),
    f.heap,n,(f.keep 1 le_rfl (by decide)).trans ptr,f.keep 2 (by decide) (by decide),
    (f.keep 3 (by decide) (by decide)).trans a.nil,f.keep 4 (by decide) (by decide),e⟩

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
