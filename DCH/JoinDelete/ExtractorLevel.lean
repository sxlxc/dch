module

public import DCH.JoinDelete.ExtractorClimb
public import DCH.JoinDelete.JoinStacks
import Mathlib.Tactic

/-! Preserve the caller’s ordered list and stacks under the same replacement. The list of hidden points is used only in the representation proof. -/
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

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}


/-- A header outside the current merger holds the unchanged sibling count. -/
structure SiblingHeader (h : Storage) (root owner child : ℕ) (T : Finset Point) (dir : ℕ) (I : Inputs) : Prop where
  left : FingerTree.Code.read h root 3=some (.ptr child)
  right : FingerTree.Code.read h root 4=some (.ptr owner)
  count : FingerTree.Code.read h child 2=some (.scalar (UpperChain T).length)
  external : External h dir I child
  different : child≠root
  distinct : child≠owner

structure Measured (before h : Storage) (root owner : ℕ) (S T : Finset Point) (dir : ℕ) (I : Inputs) : Prop where
  count : FingerTree.Code.read h owner 2=some (.scalar (S.card-1 : ℕ))
  ne : owner≠root
  free : External h dir I owner
  sibling : ∀i,SiblingHeader before root owner i T dir I → SiblingHeader h root owner i T dir I

structure Observed (before h : Storage) (root owner : ℕ) (S T : Finset Point) (dir : ℕ) (I : Inputs) : Prop where
  count : FingerTree.Code.read h owner 2=some (.scalar (S.card-1 : ℕ))
  sibling : ∀i,SiblingHeader before root owner i T dir I →
    FingerTree.Code.read h root 3=some (.ptr i) ∧ FingerTree.Code.read h root 4=some (.ptr owner) ∧
    FingerTree.Code.read h i 2=some (.scalar (UpperChain T).length)

structure Level (D : Physical.Directory) (live : Point → Bool) (root owner : ℕ) (before : Storage)
    (pre post : List Cell) (pivot : Cell) (S T : Finset Point)
    (h : Storage) (dir : ℕ) (s : Cache) (I : Inputs) (loc : LocatorTable) : Prop where
  measured : Measured before h root owner S T dir I
  inputs : PreparedCall D S h dir s I loc
  frame : ∃k, Extends k h ∧ (∀i∈k.keys,External h dir I i) ∧
    LevelFrame k D live ((S∪T) \ vertexFinset (S∪T)).toList root pre post pivot ∧
    ∀q∈(S∪T) \ vertexFinset (S∪T),∃slots, LocatorStack.Stack k (D.base q) slots ∧ root∉D.base q::slots

theorem Level.after {U : Finset Point} {owner : ℕ} {start : Storage}
    (site : Level D live root owner start pre post pivot S T h dir s I loc)
    (kept : Kept h k dir I) (sub : U⊆S∪T) :
    LevelFrame k D live (newlyVisible (S∪T) U) root pre post pivot := by
  obtain ⟨z,inside,away,before,_⟩ := site.frame
  have old : Extends z k := by
    intro i row read_
    have liveZ : i∈z.keys := Finmap.mem_of_lookup_eq_some read_
    have found := inside i row read_
    exact (kept _ (Finmap.mem_of_lookup_eq_some found) (away _ liveZ)).trans found
  have hidden (p) (hp : p∈newlyVisible (S∪T) U) :
      p∈((S∪T) \ vertexFinset (S∪T)).toList := by
    obtain ⟨vis,no⟩ := List.mem_filter.mp hp
    exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
      ⟨sub (upperVertices_subset _ (mem_upperChain.mp vis)),fun h =>
        of_decide_eq_true no (mem_upperChain.mpr (mem_vertexFinset.mp h))⟩)
  refine ⟨before.thread.extend old,SourceSplice.Extends.read old before.owner,before.base,
    SourceSplice.Extends.read old before.bottom,SourceSplice.Extends.read old before.count,?_,
    fun q hq => SourceSplice.Extends.read old (before.marked _ (hidden q hq))⟩
  intro q hq
  obtain ⟨slots,stack⟩ := before.lower q (hidden q hq)
  exact ⟨slots,JoinFork.stack_extend stack old⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
