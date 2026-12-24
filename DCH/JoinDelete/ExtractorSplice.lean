module

public import DCH.JoinDelete.ExtractorChild
import Mathlib.Tactic

/-! Recover the cost and the changed leaf set from the actual checked leaf trace. Resolve the public slot through the base before starting the descent. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {m : Mem} {x : Cell} {j : ℕ}

theorem leaf_trace {a b : TraversalState Cache}
    (step : CheckedRun.atForm publicOps live .leaf a p b L)
    (valid : a.tree.Valid layout) :
    b.store=a.store.erase p ∧ b.mergerTime=a.mergerTime ∧ b.mergerUnits=a.mergerUnits+1 ∧ L=[] := by
  cases step with
  | finish path flush check =>
    cases path with
    | leaf A B p time units =>
      generalize eq : L.reverse=out at flush
      cases flush
      cases check with
      | keep =>
        have del : Removal live (A++p::B).toFinset (A++B).toFinset p :=
          (LeafRemove.erase_geometry A B p live valid).1
        refine ⟨?_,rfl,rfl,by simpa using eq⟩
        ext q
        by_cases same : q=p
        · rw [same];simp only [TraversalState.store,Node.store,del.absent,Finset.notMem_erase]
        · simp [TraversalState.store,Node.store,same]
    | @up side c sibling m loc p time units t L child ans replaced R readout loc' =>
      cases side <;> contradiction

open Merger.Physical.BridgeCode (ops)
def locateSlot : ExtractorMove.Code := ops [.read 0 6 2,.read 2 4 2]
def firstErase : Routine 16 9 := .seq 0 (locateSlot.code 0) (climb (fun _ => leaf))

theorem locateSlot_exec (link : Link D m.heap g x j) (ptr : m.reg 0=.ptr (D.base x.point)) :
    locateSlot.exec m=some (m.put 2 (.ptr x.addr)) := by
  obtain ⟨row,hrow,atLeaf⟩ := fetch link.index
  obtain ⟨s,hs,atParent⟩ := fetch link.parent
  simp [locateSlot,BridgeCode.ops,BridgeCode.Script.exec,BridgeCode.Atom.exec,ptr,hrow,atLeaf,hs,atParent,Store.put,Function.update_idem]

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
