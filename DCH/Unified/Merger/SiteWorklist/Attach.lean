module

public import DCH.Unified.Merger.SiteWorklist.Exchange
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Packet
open Fusion

def fill (x : Site) (b : Span) (prev : Word) : Site :=
  { x with cell := { x.cell with nextSite := prev, leftBound := b.left, rightBound := b.right, polarity := true }, leftUsed := false, rightUsed := false }

/-- Move one candidate tree onto the simple-site stack. The fused cut
cell is consumed and its two contacts replace the provisional bounds. -/
def step : Micro := .seqList [
  .read 34 0 1,.read 34 1 2,.read 34 2 3,.free 34,.read 35 0 4,.const 1 5,
  .write 35 0 32,.write 35 1 2,.write 35 2 3,.write 35 5 5,
  .copy 35 32,.copy 4 35,.copy 1 34]

def Queue (base : Rows 10) (s : State) (xs : List Site) (bs : List Span) (ys : List Site) :=
  s.reg 33 = .nil ∧ ∃ f g, WorklistRep base (s.reg 32) ys f ∧
    WorklistRep f (s.reg 35) xs g ∧ Link g (s.reg 34) bs s.heap

variable {s : State} {base g : Rows 10} {xs ys : List Site} {bs : List Span}
    {x : Site} {b : Span}

theorem step_runs (a : Queue base s (x::xs) (b::bs) ys) :
    ∃ t, (step.toRoutine 33).Runs s t step.cost s.size ∧
      Queue base t xs bs (fill x b (s.reg 32)::ys) := by
  obtain ⟨nil,f,g,out,packets,spans⟩ := a
  generalize cur : s.reg 34 = p at spans
  generalize heap : s.heap = u at spans
  cases spans with
  | @cons i w _ _ h tail fresh =>
    generalize front : s.reg 35 = q at packets
    cases packets with
    | @cons j _ _ tree rest one todo sep n =>
      let y := fill x b (s.reg 32)
      have read : h.lookup j = some x.cell.row := tail.lookup _ _ (Finmap.lookup_insert ..)
      have eq : Function.update (Function.update (Function.update (Function.update x.cell.row
          0 (s.reg 32)) 1 b.left) 2 b.right) 5 (.scalar 1) = y.cell.row := by
        funext k
        fin_cases k <;> simp [SiteRow.row,y,fill,Splitter.bitWord]
      have m : j ∈ (tree ∪ rest).insert j x.cell.row := Finmap.mem_insert.mpr (.inl rfl)
      have links := tail.patch m y.cell.row
      rw [Finmap.insert_insert] at links
      have dg : tree.Disjoint f := fun l m u => sep l m (todo.sub u)
      have nf : j ∉ tree ∪ f := fun u => n ((todo.grow sep).sub u)
      have acc : WorklistRep base (.ptr j) (y::ys) ((tree ∪ f).insert j y.cell.row) :=
        .cons one out dg nf
      have rem := (todo.grow sep).addRow n y.cell.row
      have ex : ∃ t, step.exec s = some t ∧ Queue base t xs bs (y::ys) := by
        have r₀ : b.row w 0 = w := rfl
        have r₁ : b.row w 1 = b.left := rfl
        have r₂ : b.row w 2 = b.right := rfl
        have r₃ : x.cell.row 0 = x.cell.nextSite := rfl
        simp +decide [step,Step.seqList,Step.exec,Store.put,cur,front,heap,erase fresh,
          read,r₀,r₁,r₂,r₃,eq,Queue,nil]
        exact ⟨_,acc,_,rem,links⟩
      obtain ⟨t,ev,post⟩ := ex
      exact ⟨t,(Step.sound _ _ ev).1,post⟩

end Packet

end DCH.Unified.Merger.SiteWorklist
