module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Slice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp SymbolicApply
open FingerTree24Mut (Step)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
namespace Scan

def advance (back : Bool) : Splitter.Micro := .seqList [
  .copy 1 3,.read 1 (link back) 1,.ifEq 2 27 (.clear 29) .skip]

def body (back : Bool) := Splitter.ClosedTree.branch 1 5
  (liftCode ((Step.clear 29).toRoutine 27))
  (Splitter.ClosedTree.seq (RayBit.bit back 4 2) (liftCode ((advance back).toRoutine 27)))

def loop (back : Bool) := Splitter.ClosedTree.loop (body back)
def fee := Color.clock + 14

def result (s : Splitter.Mem) (b : Bool) (w : Word) :=
  let t := ((s.put 2 (Splitter.bitWord b)).put 3 (s.reg 1)).put 1 w
  if b then t else t.put 29 .nil

def rest (ray : SymShortcut) : List TaggedPoint → List TaggedPoint
  | [] => []
  | v::vs => if strictlyAbove v ray then rest ray vs else vs

def Keep (s t : Splitter.Mem) :=
  t.heap = s.heap ∧ ∀ j : Fin 32, j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 29 → t.reg j = s.reg j

variable {s : Splitter.Mem} {ray : SymShortcut} {v : TaggedPoint} {back : Bool}
    {stop : Word} {vs : List TaggedPoint} {i a : ℕ} {r : TieBookWrapper.Row}

theorem compare_runs (nil : s.reg 27 = .nil) (cur : s.reg 1 = .ptr i) (rd : s.heap.lookup i = some r)
    (pay : RayBit.Payload s.heap back r a) (pt : TaggedPointRow s.heap a v)
    (line : Color.Stored (s.extend (fun _ => .nil)) 4 ray) :
    Run (RayBit.bit back 4 2) s (s.put 2 (Splitter.bitWord (strictlyAbove v ray)))
      (Color.clock + 4) s.size := by
  intro e
  obtain ⟨j,l,n,ptr,stored⟩ := line
  rw [Splitter.ClosedTree.low] at ptr
  obtain ⟨t,run,h,bit,k⟩ := RayBit.bit_runs (s.extend e) back 4 2 (p:=v) (sc:=ray)
    (by simp [cur]) (by simp [nil]) ⟨_,rd,pay⟩ pt ⟨j,l,n,by simp [ptr],stored⟩
  have eq : Splitter.ClosedTree.base t =
      s.put 2 (Splitter.bitWord (strictlyAbove v ray)) := by
    simp only [Splitter.ClosedTree.base,Store.base,Store.put,Store.mk.injEq]
    refine ⟨?_,h⟩
    funext j
    change t.reg (Color.port j) = _
    by_cases a : j = 2
    · subst j; simp [bit]
    simp [k j a,a]
  refine ⟨t.extra (R:=32),?_⟩
  rw [←eq,Splitter.ClosedTree.base,Store.extend_base]
  exact run

theorem body_runs (back : Bool) (ne : Word.ptr i ≠ stop)
    (cur : s.reg 1 = .ptr i) (rd : s.heap.lookup i = some r)
    (pay : RayBit.Payload s.heap back r a) (pt : TaggedPointRow s.heap a v)
    (line : Color.Stored (s.extend (fun _ => .nil)) 4 ray)
    (end_ : s.reg 5 = stop) (nil : s.reg 27 = .nil) :
    Run (body back) s (result s (strictlyAbove v ray) (r (link back))) (fee-2) s.size := by
  have cmp := compare_runs nil cur rd pay pt line
  have h : s.reg 1 ≠ s.reg 5 := by rw [cur,end_];exact ne
  let t := s.put 2 (Splitter.bitWord (strictlyAbove v ray))
  have ev : (advance back).exec t = some (result s (strictlyAbove v ray) (r (link back))) := by
    cases e : strictlyAbove v ray <;>
      simp +decide [advance,Step.seqList,Step.exec,result,t,Store.put,e,cur,rd,nil,Splitter.bitWord]
  have go : ((advance back).toRoutine 27).Runs t _ 6 s.size := (Step.sound _ _ ev).1
  exact (Run.no h (cmp.seq (lifted go))).mono (by unfold fee;omega) (by simp)

theorem rest_le (ray : SymShortcut) (vs : List TaggedPoint) : (rest ray vs).length ≤ vs.length := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih => rw [rest];split <;> simp;omega

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
