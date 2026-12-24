module

public import DCH.Unified.Merger.SiteWorklist.Project
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

abbrev Wires := Fin 10 → Fin 48

def write (p : Wires) : Micro := .seqList [
  .alloc 47,.write 47 0 (p 0),.write 47 1 (p 1),.write 47 2 (p 2),
  .write 47 3 (p 3),.write 47 4 (p 4),.write 47 5 (p 5),.write 47 6 (p 6),
  .write 47 7 (p 7),.write 47 8 (p 8),.write 47 9 (p 9),.copy 47 (p 0)]

def putRow (s : State) (p : Wires) (r : Row) : State :=
  let i := s.heap.keys.sup Nat.succ
  ⟨((s.put 47 (.ptr i)).put (p 0) (.ptr i)).reg,s.heap.insert i r⟩

theorem write_exec {s : State} {p : Wires} {x : SiteRow} (ne : ∀ j, p j ≠ 47)
    (fields : ∀ j, s.reg (p j) = x.row j) :
    (write p).exec s = some (putRow s p x.row) := by
  simp [write,Step.seqList,Step.exec,Store.put,Function.update_of_ne (ne _),fields,putRow]
  congr 1
  funext j
  fin_cases j <;> simp

def wiresR : Wires := ![32,44,36,43,38,39,33,7,8,9]
def wiresL : Wires := ![32,35,44,37,42,39,33,0,24,25]
def wiresOut : Wires := ![34,35,36,37,38,39,29,0,33,33]

def forkStep := Step.seq (write wiresR) (write wiresL)

def childR (x : Site) (i : ℕ) (v : Projection) (s : State) (q : ℕ) : Site :=
  ⟨⟨x.cell.nextSite,v.bound,x.cell.rightBound,v.after,x.cell.outerTail,x.cell.polarity,
    false,s.reg 7,s.reg 8,s.reg 9⟩,x.inner.drop (i-1),physSplitter.scale*q,true,x.rightUsed⟩

def childL (x : Site) (i : ℕ) (v : Projection) (s : State) (p j : ℕ) : Site :=
  ⟨⟨.ptr j,x.cell.leftBound,v.bound,x.cell.outerHead,v.before,x.cell.polarity,
    false,s.reg 0,s.reg 24,s.reg 25⟩,x.inner.take i,physSplitter.scale*p,x.leftUsed,true⟩

def paused (x : Site) (s : State) (z : ℕ) : Site :=
  ⟨{ x.cell with nextSite := s.reg 34, closed := true, splitterHandle := s.reg 0, first := .nil, last := .nil },x.inner,z,x.leftUsed,x.rightUsed⟩

variable {s u : State} {x : Site} {v : Projection} {i p q : ℕ}

theorem fork_exec (ctx : Context s x.cell) (pj : Projected s u v) (i p q : ℕ) :
    let right := childR x i v s q
    let left := childL x i v s p (s.heap.keys.sup Nat.succ)
    let y := putRow u wiresR right.cell.row
    forkStep.exec u = some (putRow y wiresL left.cell.row) := by
  intro right left y
  have k (j : Fin 48) (a : j ≠ 1) (b : j ≠ 4) (c : j ≠ 6) (d : j.val < 42) :=
    pj.keep j a b c d
  have r : (write wiresR).exec u = some y := by
    apply write_exec (by decide)
    intro j
    fin_cases j <;> simp +decide [wiresR,SiteRow.row,right,childR,Splitter.bitWord,
      pj.bound,pj.after,k,ctx.next,ctx.right,ctx.tail,ctx.nil,ctx.polarity]
  rw [forkStep,Step.exec,r,Option.bind_some]
  apply write_exec (by decide)
  intro j
  fin_cases j <;> simp +decide [wiresL,SiteRow.row,left,childL,Splitter.bitWord,
    y,putRow,Store.put,wiresR,pj.heap,pj.bound,pj.before,k,ctx.left,ctx.head,ctx.nil,ctx.polarity]

theorem publish_exec (ctx : Context s x.cell) (flag : s.reg 29 = .scalar 1) (z : ℕ) :
    (write wiresOut).exec s = some (putRow s wiresOut (paused x s z).cell.row) := by
  apply write_exec (by decide)
  intro j
  fin_cases j <;> simp +decide [wiresOut,SiteRow.row,paused,Splitter.bitWord,
    ctx.left,ctx.right,ctx.head,ctx.tail,ctx.polarity,ctx.nil,flag]
  rfl

end DCH.Unified.Merger.SiteWorklist
