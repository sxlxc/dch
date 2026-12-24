module

public import DCH.JoinDelete.ExtractorRouteCache
import Mathlib.Tactic

/-! One physical dispatch is exactly one public operation with the same report in the transferred packet. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

local notation "next_" => successorBook w b book e a
local notation "post_" => (Port.Store.mk a.state fields)
local notation "run_" => Port.Invoked D h dir l r w b book e a fields z u t i
local notation "answer_" => reply w z b book e a

theorem kept (call : run_) :
    Handle.Kept Books.ops (cache w b book) (e.next w.input) (names z next_) := by
  obtain ⟨_,_,same,_⟩ := Books.replace_correct call.prior.ready call.eligible.edit call.manager
  intro addr q value vis still
  have key : addr=book.locate q := Paper.unique call.prior.ready vis value
  have slot : (next_).locate q=book.locate q := same q vis still
  have agree := (ready call).agree q (by rw [call.update];exact still)
  rw [slot] at agree
  change names z next_ addr=names w book addr
  rw [key,agree,(prior call).agree q vis]
  exact call.changed.stable _ (upperVertices_subset _ (mem_upperChain.mp vis))

theorem issued (call : run_) :
    ops.replace (cache w b book) e.side (w.loc e.point) e.packet answer_ := by
  have hit := (prior call).read call.eligible.edit.exposed
  refine ⟨e.point,a,names z next_,hit,?_,kept call,rfl⟩
  change Books.ops.replace b.paper e.side ((names w book).symm (w.loc e.point)) e.packet a
  rw [←(prior call).agree _ call.eligible.edit.exposed,Equiv.symm_apply_apply]
  exact call.manager

theorem ordered (call : run_) :
    (answer_).output=(e.output w.input).map z.loc := by
  obtain ⟨_,out,_⟩ := Books.replace_correct call.prior.ready call.eligible.edit call.manager
  change a.output.map (names z next_)=_
  rw [out,List.map_map]
  exact List.map_congr_left fun q m => (ready call).agree q
    (by rw [call.update];exact (List.mem_filter.mp m).1)

theorem decoded (call : run_) :
    (answer_).output.map (ops.read (answer_).state)=(e.output w.input).map some := by
  rw [state_eq call,ordered call,List.map_map]
  exact List.map_congr_left fun q m => (ready call).read
    (by rw [call.update];exact (List.mem_filter.mp m).1)

theorem packet (call : run_) :
    Transfer D t.heap (e.output w.input) (t.reg 0) (named z post_ next_)
      (fun k => layout (answer_).state z.input (named z post_ next_) ∧
        Stored D dir l r z.a z.b z.input z.loc k) := by
  obtain ⟨rest,xs,st,ext,hd,chain,pts,refs,fresh⟩ := call.correct.2.1.contents
  rw [state_eq call]
  exact ⟨rest,xs,⟨(ready call).represented,st⟩,ext,hd,chain,pts,refs,fresh⟩

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
