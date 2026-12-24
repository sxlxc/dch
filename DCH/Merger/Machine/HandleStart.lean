module

public import DCH.Merger.Machine.HandleFramed
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Two entry conventions for Create. A caller that supplies the chains
retains the charge for its frame. Count the bases and shells in the local
peak as well as every row above the entry heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Handle
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}
  {m : Memory} {dir l r : ℕ} {A B : List Cell} {entries : List Item}

inductive Started (I : Inputs) (g : Point → ℕ) (time peak : ℕ) : Prop
  | standalone (reply : CallResult Creation.program.machine.State)
      (run : Creation.program.evaluates (Creation.program.startCreate I.left I.right) reply)
      (out : reply.output=I.visible.map g) (work : time=reply.time) (space : peak=reply.peak)
  | framed (input : Memory) (reply : CallResult Creation.program.machine.State)
      (h : Storage) (dir l r : ℕ) (A B : List Cell) (es : List Item)
      (lhs : input.regs 0=head A) (rhs : input.regs 1=head B)
      (one : Chain input.heap 1 A) (two : Chain input.heap 1 B)
      (ran : Creation.program.evaluates ⟨Creation.createStart,input.regs,input.heap⟩ reply)
      (out : reply.output=I.visible.map g)
      (ready : Creation.Ready ⟨reply.state.reg,h⟩ I dir l r A B es)
      (labels : g=locate es) (work : time=reply.time)
      (space : peak=reply.peak-input.heap.keys.card+2*(I.left.length+I.right.length))

theorem Started.total (legal : I.Legal) :
    ∃g time peak, Started I g time peak ∧ Set.InjOn g {p | p∈I.visible} := by
  obtain ⟨⟨reply,ev⟩,ok⟩ := Creation.create I legal (fun _ => none) (by simp)
  obtain ⟨loc,bases,rep,_,_,out,_⟩ := ok reply ev
  exact ⟨loc.locate,reply.time,reply.peak,.standalone reply ev out rfl rfl,
    LocatorTable.injOn rep.valid⟩

theorem Started.bound {g time peak} (run : Started I g time peak) (legal : I.Legal) :
    time≤112*(1+I.left.length+I.right.length) ∧ peak≤4*(1+I.left.length+I.right.length) := by
  cases run with
  | standalone reply ran _ _ _ =>
    obtain ⟨_,ok⟩ := Creation.create I legal (fun _ => none) (by simp)
    obtain ⟨_,_,_,_,_,_,tm,pk,_⟩ := ok reply ran
    omega
  | framed input reply h dir l r A B es lhs rhs one two ran out ready _ _ _ =>
    obtain ⟨tm,pk⟩ := elapsed ready input reply lhs rhs one two ran
    omega

end DCH.Merger.Physical.Handle
