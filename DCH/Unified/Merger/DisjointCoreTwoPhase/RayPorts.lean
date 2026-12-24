module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical
open Shadow (lineWord)

open PerturbCmp SymbolicApply
open FingerTree24Mut (Step)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
namespace Scan

def prepare (back : Bool) : Splitter.Micro := .seqList [
  .read 0 (boundField back) 6,.read 6 2 4,.read 6 3 5,.read 0 (outer back) 1,
  .clear 27,.const 1 29,.clear 3,.clear 2]

/-- Keep the hit locator itself. Register 1 has already advanced past it. -/
def publish (back : Bool) : Splitter.Micro := .seqList [
  .const Kind.established.code 7,.write 6 0 7,.write 0 (outer back) 3]

def code (back : Bool) := Splitter.ClosedTree.seq (liftCode ((prepare back).toRoutine 27))
  (Splitter.ClosedTree.seq (loop back) (liftCode ((publish back).toRoutine 27)))

def establish (d : BoundRec) := {d with kind := Kind.established}

def updated (z : SiteData) (back : Bool) :=
  if back then {z with hi := establish z.hi} else {z with lo := establish z.lo}

variable {z : SiteData} {back : Bool} {s : Splitter.Mem} {p q l r w stop : Word}

theorem prepare_runs (cur : s.reg 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bound : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop)) :
    ∃ u, ((prepare back).toRoutine 27).Runs s u 15 s.size ∧ u.heap = s.heap ∧
      u.reg 0 = .ptr z.addr ∧ u.reg 6 = .ptr (boundary z back).addr ∧
      u.reg 4 = lineWord (boundary z back).line ∧ u.reg 5 = stop ∧
      u.reg 1 = (if back then r else l) ∧ u.reg 27 = .nil ∧
      u.reg 29 ≠ .nil ∧ u.reg 2 = .nil ∧ u.reg 3 = .nil := by
  let d := boundary z back
  let u := (((((((s.put 6 (.ptr d.addr)).put 4 (lineWord d.line)).put 5 stop).put
    1 (if back then r else l)).put 27 .nil).put 29 (.scalar 1)).put 3 .nil).put 2 .nil
  have b : siteRow z p q l r w (boundField back) = .ptr d.addr := by cases back <;> rfl
  have a : siteRow z p q l r w (outer back) = (if back then r else l) := by cases back <;> rfl
  change s.heap.lookup d.addr = some (boundRow d stop) at bound
  have ev : (prepare back).exec s = some u := by
    simp +decide [prepare,Step.seqList,Step.exec,cur,site,b,a,bound,u,Store.put]
    rfl
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_⟩
  simp +decide [u,Store.put,d,cur]

def change (h : Heap) (z : SiteData) (back : Bool) (p q l r w stop x : Word) :=
  let d := boundary z back
  (h.insert d.addr (boundRow (establish d) stop)).insert z.addr
    (siteRow (updated z back) p q (if back then l else x) (if back then x else r) w)

theorem publish_runs (cur : s.reg 0 = .ptr z.addr)
    (ptr : s.reg 6 = .ptr (boundary z back).addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bound : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (apart : z.addr ≠ (boundary z back).addr) :
    ∃ u, ((publish back).toRoutine 27).Runs s u 5 s.size ∧
      u.heap = change s.heap z back p q l r w stop (s.reg 3) ∧
      u.reg 1 = s.reg 1 ∧ u.reg 2 = s.reg 2 ∧ u.reg 3 = s.reg 3 ∧ u.reg 0 = s.reg 0 := by
  let d := boundary z back
  let u : Splitter.Mem := ⟨(s.put 7 (.scalar Kind.established.code)).reg,
    change s.heap z back p q l r w stop (s.reg 3)⟩
  have br : Function.update (boundRow d stop) 0 (.scalar Kind.established.code) =
      boundRow (establish d) stop := by funext j;fin_cases j <;> rfl
  have sr : Function.update (siteRow z p q l r w) (outer back) (s.reg 3) =
      siteRow (updated z back) p q (if back then l else s.reg 3)
        (if back then s.reg 3 else r) w := by
    cases back <;> funext j <;> fin_cases j <;> rfl
  change s.heap.lookup d.addr = some (boundRow d stop) at bound
  change z.addr ≠ d.addr at apart
  have ev : (publish back).exec s = some u := by
    simp +decide [publish,Step.seqList,Step.exec,cur,site,ptr,bound,Store.put,
      Finmap.lookup_insert_of_ne _ apart,u,change,show boundary z back = d from rfl,br,sr]
  exact ⟨u,(Step.sound _ _ ev).1,rfl,rfl,rfl,rfl,rfl⟩

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
