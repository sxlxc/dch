module

public import DCH.JoinDelete.ExtractorRouteAdvertise
import Mathlib.Tactic

/-! The report supplies exactly the new visibility bits after a deletion. The update leaves all deletion bits unchanged. -/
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
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

variable {S T : Finset Point}
theorem signal_update {q : Point} (step : Removal live S T p) :
    (q∈newlyVisible S T ∨ q≠p ∧ q∈UpperChain S) ↔ q∈UpperChain T := by
  simp only [newlyVisible,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · rintro (⟨a,_⟩|⟨ne,h⟩)
    · exact a
    have top := mem_upperChain.mp h
    have mem := step.preserve q (upperVertices_subset _ top) ne (.inr (mem_vertexFinset.mpr top))
    exact mem_upperChain.mpr (upperVertex_persists (upperClosure_mono step.subset) top mem)
  intro hit
  by_cases old : q∈UpperChain S
  · exact .inr ⟨fun eq => step.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hit)),old⟩
  exact .inl ⟨hit,old⟩

theorem Lit.signals (effect : Lit x.heap k xs) (ix : Index D x y slots F)
    (data : xs.map Cell.point=newlyVisible S T) (bases : ∀c∈xs,c.base=D.base c.point)
    (inside : T⊆F) (step : Removal (fun _ => true) S T p)
    (old : Signals D x.heap F live (fun q => q≠p ∧ q∈UpperChain S)) :
    Signals D k F live (fun q => q∈UpperChain T) := by
  intro q hq
  have mem : D.base q∈xs.map Cell.base ↔ q∈newlyVisible S T := by
    rw [←data]
    constructor
    · intro hit
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
      have found : c.point∈newlyVisible S T := data ▸ List.mem_map_of_mem hc
      have here := inside (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp found).1))
      exact List.mem_map.mpr ⟨_,hc,ix.base_eq here hq ((bases c hc).symm.trans eq)⟩
    intro hit
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨c,hc,(bases _ hc).trans (congrArg D.base eq)⟩
  obtain ⟨mark,seen⟩ := old _ hq
  obtain ⟨row,lk,_,_⟩ := (ix _ hq).base
  change x.heap.lookup (D.base q)=some row at lk
  have next := signal_update (q:=q) step
  unfold FingerTree.Code.read at mark seen ⊢
  rw [effect]
  by_cases hit : q∈newlyVisible S T
  · have show_ := next.mp (.inl hit)
    rw [ite_eq_left (mem.mpr hit),lk]
    rw [lk] at mark
    refine ⟨?_,?_⟩
    · exact mark
    · simp [show_,flag]
  have iff_ : (q≠p ∧ q∈UpperChain S) ↔ q∈UpperChain T := by simpa only [hit,false_or] using next
  rw [ite_eq_right (mt mem.mp hit)]
  refine ⟨mark,?_⟩
  apply seen.trans
  apply congrArg some
  apply congrArg (flag (D.base q))
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact iff_)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
