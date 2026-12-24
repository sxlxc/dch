module
public import DCH.Unified.Merger.DisjointCoreCreate.KeyRange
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

def gated (n : ℕ) (a : ℝ) : Micro := .seq (.const n 6) (.ifEq 5 6 (.const a 7) .skip)
def decodeTag : Micro := .seqList [.const 0 7,gated 3 (-1),gated 4 1,gated 5 (-1),
  gated 6 1,gated 7 (-2),gated 8 2,gated 9 (-2),gated 10 2]

theorem decode_exec (s : Mem) (tag : Tag) (eq : s.reg 5 = .scalar tag.code) :
    decodeTag.exec s = some ((s.put 6 (.scalar (↑(10 : ℕ)))).put 7 (.scalar (bias tag))) := by
  have reorder (z : Mem) (x y : Word) : (z.put 7 x).put 6 y = (z.put 6 y).put 7 x := by
    simp only [Store.put,Function.update_comm (show (7 : Fin 16) ≠ 6 by decide)]
  have collapse (z : Mem) (i : Fin 16) (x y : Word) : (z.put i x).put i y = z.put i y := by
    simp [Store.put]
  have keep (z : Mem) (i : Fin 16) (x : Word) (h : 5 ≠ i) :
      (z.put i x).reg 5 = z.reg 5 := Function.update_of_ne h ..
  have read (z : Mem) (x : Word) : (z.put 6 x).reg 6 = x := by simp [Store.put]
  simp +decide only [decodeTag,gated,Step.seqList,Step.exec,Option.bind_some,read,reorder,collapse]
  cases tag with
  | boundary b =>
    obtain ⟨l,e⟩ := b
    cases l <;> cases e <;> simp +decide [Tag.code,boundaryIdx,bias,
      reorder,collapse,keep,eq]
  | _ => simp +decide [Tag.code,bias,reorder,collapse,keep,eq]

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
