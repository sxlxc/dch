module

public import DCH.Unified.Merger.SiteWorklist.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Ray
open SymbolicApply PerturbCmp
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)

structure Vertex where
  addr : ℕ
  point : TaggedPoint

def front (stop : Word) : List Vertex → Word
  | [] => stop
  | v::_ => .ptr v.addr

def link (back : Bool) : Fin 10 := if back then 0 else 1

def Chain (h : Rows 10) (back : Bool) (stop : Word) : List Vertex → Prop
  | [] => True
  | v::vs => .ptr v.addr ≠ stop ∧
    (∃ r a, h.lookup v.addr = some r ∧ r (link back) = front stop vs ∧
      r 9 = .ptr a ∧ TaggedPointRow h a v.point) ∧ Chain h back stop vs

structure Slice (h : Rows 10) (head tail : Word) (vs : List Vertex) : Prop where
  stores : ∃ before after, head = front after vs ∧ tail = front before vs.reverse ∧
    Chain h false after vs ∧ Chain h true before vs.reverse

def advance (back : Bool) : Splitter.Micro :=
  .ifEq 2 27 (.clear 29) (.seq (.copy 1 3) (.read 1 (link back) 1))

def body (back : Bool) := Splitter.ClosedTree.branch 1 5
  (liftCode ((Step.clear 29).toRoutine 27))
  (Splitter.ClosedTree.seq (Color.bit 4 2) (liftCode ((advance back).toRoutine 27)))

def scan (back : Bool) := Splitter.ClosedTree.loop (body back)
def fee := Color.clock+8

variable {s : Splitter.Mem} {ray : SymShortcut} {v : Vertex} {back : Bool}
    {stop : Word} {vs : List Vertex}

theorem compare_runs {a b : ℕ} (item : s.reg 1 = .ptr a)
    (pay : Splitter.Points s.heap (.ptr a) (.ptr b))
    (pt : TaggedPointRow s.heap b v.point)
    (line : MergerReplace.Probe.Line s.heap (s.reg 4) ray) :
    Run (Color.bit 4 2) s (s.put 2 (Splitter.bitWord (strictlyAbove v.point ray)))
      Color.clock s.size := by
  intro e
  obtain ⟨i,l,r,addr,stored⟩ := line
  obtain ⟨t,run,h,bit,k⟩ := Color.bit_runs (s.extend e) 4 2 (p:=v.point) (sc:=ray)
    (by simp [item]) pay pt ⟨i,l,r,by simp [addr],stored⟩
  have eq : Splitter.ClosedTree.base t =
      s.put 2 (Splitter.bitWord (strictlyAbove v.point ray)) := by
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

def next (s : Splitter.Mem) (b : Bool) (w : Word) :=
  let t := s.put 2 (Splitter.bitWord b)
  if b then (t.put 3 (s.reg 1)).put 1 w else t.put 29 .nil

theorem body_runs (chain : Chain s.heap back stop (v::vs))
    (cur : s.reg 1 = .ptr v.addr) (line : MergerReplace.Probe.Line s.heap (s.reg 4) ray)
    (end_ : s.reg 5 = stop) (nil : s.reg 27 = .nil) :
    Run (body back) s (next s (strictlyAbove v.point ray) (front stop vs)) (fee-2) s.size := by
  obtain ⟨ne,⟨r,a,lk,n,pay,pt⟩,_⟩ := chain
  have cmp := compare_runs (v:=v) (b:=a) cur ⟨r,lk,pay⟩ pt line
  have h : s.reg 1 ≠ s.reg 5 := by rw [cur,end_];exact ne
  let t := s.put 2 (Splitter.bitWord (strictlyAbove v.point ray))
  have ev : (advance back).exec t = some (next s (strictlyAbove v.point ray) (front stop vs)) := by
    cases e : strictlyAbove v.point ray <;>
      simp +decide [advance,Step.exec,next,t,Store.put,e,cur,lk,n,nil,Splitter.bitWord]
  have go : ((advance back).toRoutine 27).Runs t _ 4 s.size := (Step.sound _ _ ev).1
  exact (Run.no h (cmp.seq (lifted go))).mono (by unfold fee;omega) (by simp)

end Ray

end DCH.Unified.Merger.SiteWorklist
