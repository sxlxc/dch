module

public import DCH.JoinDelete.ExtractorRouteSurfaceFee
import Mathlib.Tactic

/-! Interpret the actual report in the presence of deferred hidden deletions. -/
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

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

variable {src : Entry}
local notation "active_" => Active D h x y F slots l r l₀ (leaf_) R U sd d
local notation "afterX_" => (x'.movedTo dst.heap)
local notation "afterY_" => (y'.movedTo dst.heap)
local notation "current_" => Active D client_ afterX_ afterY_ F (added (added slots A) B)
  l r l₀ (without_) R U sd d
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst


local notation "previous_" => (oldSet_∪R∪U)
local notation "later_" => (newSet_∪R∪U)

variable {S T : Finset Point}

/-- Represented points include marked records until they reach the hull. -/
def remainingSet (S : Finset Point) (live : Point → Bool) :=
  S.filter (fun q => live q=true)

def CleanTop (S : Finset Point) (live : Point → Bool) :=
  ∀q∈UpperChain S,live q=true

theorem CleanTop.exact (old : CleanTop S live) : UpperChain (remainingSet S live)=UpperChain S := by
  have sub : remainingSet S live⊆S := Finset.filter_subset _ _
  have same := closure_eq_of_vertices_live sub (by
    intro q hq
    exact Finset.mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp hq),
      old q (mem_upperChain.mpr (mem_vertexFinset.mp hq))⟩)
  have eq : vertexFinset (remainingSet S live)=vertexFinset S := by
    ext q
    simp only [mem_vertexFinset,upperVertices,same]
  unfold UpperChain
  rw [eq]

theorem CleanTop.erase (old : CleanTop S live) (step : Removal (fun _ => true) S T p)
    (fresh : ∀q∈newlyVisible S T,live q=true) :
    CleanTop T (markBit live p) := by
  intro q hq
  have ne : q≠p := fun eq => step.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hq))
  rw [markBit,ite_eq_right ne]
  exact ((signal_update step).mpr hq).elim (fresh _) (fun kept => old q kept.2)

theorem remaining_mark (S : Finset Point) (live : Point → Bool) (p : Point) :
    remainingSet S (markBit live p)=(remainingSet S live).erase p := by
  ext q
  by_cases e : q=p <;> simp [remainingSet,markBit,e]

theorem remaining_delete (step : Removal (fun _ => true) S T p) (live : Point → Bool) :
    remainingSet T (markBit live p)=(remainingSet S live).erase p := by
  rw [remaining_mark]
  ext q
  simp only [Finset.mem_erase,remainingSet,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,step.subset h.2.1,h.2.2⟩,
    fun h => ⟨h.1,step.preserve q h.2.1 h.1 (.inl rfl),h.2.2⟩⟩

theorem CleanTop.report (old : CleanTop S live) (step : Removal (fun _ => true) S T p)
    (fresh : ∀q∈newlyVisible S T,live q=true) :
    newlyVisible S T=newlyVisible (remainingSet S live) ((remainingSet S live).erase p) := by
  rw [←remaining_delete step live,newlyVisible,newlyVisible,old.exact,(old.erase step fresh).exact]

theorem CleanTop.hidden (old : CleanTop S live) (hide : p∉UpperChain S) :
    CleanTop S (markBit live p) ∧ newlyVisible (remainingSet S live) ((remainingSet S live).erase p)=[] := by
  have now : CleanTop S (markBit live p) := by
    intro q hq
    rw [markBit,ite_eq_right (fun eq : q=p => hide (eq ▸ hq))]
    exact old q hq
  refine ⟨now,?_⟩
  rw [←remaining_mark,newlyVisible,old.exact,now.exact]
  exact List.filter_eq_nil_iff.mpr fun q hq => by simp only [hq,not_true_eq_false,decide_false,Bool.false_eq_true,not_false_eq_true]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
