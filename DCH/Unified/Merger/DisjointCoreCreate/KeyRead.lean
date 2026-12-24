module
public import DCH.Unified.Merger.DisjointCoreCreate.KeyCode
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

namespace Payload

def fetch : Micro := .seqList [.read 0 2 3,.read 3 2 5,.read 3 0 4]
def scale : TieBookWrapper.Code := Assignment.routine (.arithmetic .mul 2 7 9) 10
def shift : TieBookWrapper.Code := Assignment.routine (.arithmetic .add 4 9 9) 10
def readKey : TieBookWrapper.Code := .seq 8 (fetch.toRoutine 8)
  (.seq 8 (decodeTag.toRoutine 8) (.seq 8 scale shift))

def Source (h : Heap) (v : Loc) (w : Word) :=
  (∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧ r 3 = w) ∧
    h.lookup v.cache = some (cacheRow v)

variable {s : Mem} {v : Loc} {r : ℝ} {w : Word}

theorem readKey_runs (src : Source s.heap v w) (cur : s.reg 0 = .ptr v.addr)
    (b : s.reg 2 = .scalar r) :
    ∃ t, readKey.Runs s t 64 s.size ∧ t.heap = s.heap ∧
      t.reg 3 = .ptr v.cache ∧ t.reg 9 = .scalar (key r v) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ t.reg 10 = s.reg 10 := by
  obtain ⟨⟨_,lk,c,_⟩,k⟩ := src
  let y := ((s.put 3 (.ptr v.cache)).put 5 (.scalar v.point.tag.code)).put 4 (.scalar v.point.pt.1)
  let z := (y.put 6 (.scalar (↑(10 : ℕ)))).put 7 (.scalar (bias v.point.tag))
  let u := z.put 9 (.scalar (r*bias v.point.tag))
  have ev : fetch.exec s = some y := by
    simp +decide [fetch,Step.seqList,Step.exec,Store.put,cur,lk,c,k,y];rfl
  have d := decode_exec y v.point.tag (by simp +decide [y,Store.put])
  have one := (Step.sound _ 8 ev).1
  have two := (Step.sound _ 8 d).1
  have three : scale.Runs z u 1 s.size := by
    apply Assignment.runs
    simp +decide [Assignment.eval,Arithmetic.eval,u,z,y,Store.put,b]
  have four : shift.Runs u (u.put 9 (.scalar (key r v))) 1 s.size := by
    apply Assignment.runs
    simp +decide [Assignment.eval,Arithmetic.eval,u,z,y,Store.put,key,index]
  refine ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by decide) (by exact max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),rfl,?_⟩
  simp +decide [u,z,y,Store.put]

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
