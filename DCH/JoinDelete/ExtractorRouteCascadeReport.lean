module

public import DCH.JoinDelete.ExtractorRouteCascadeBill
import Mathlib.Tactic

/-! The final list after recursive removals is the ordered live report. -/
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
variable {g : Route} {cur last mid : Cursor} {live : Point → Bool} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

variable {S T Z : Finset Point} {L₁ L₂ Q : List Point}

/-- Erasing a pivot and any number of marks it exposes has the same
public effect as one deletion in the live set. -/
theorem surviving_report (clean : CleanTop S live)
    (old : UpperChain S=L₁++p::L₂) (act : Removal (fun _ => true) S T p)
    (chain : UpperChain Z=L₁++Q++L₂) (lit : ∀q∈Q,markBit live p q=true)
    (sub : Z⊆T) (keep : ∀q∈T,markBit live p q=true → q∈Z) :
    CleanTop Z (markBit live p) ∧
    remainingSet Z (markBit live p)=(remainingSet S live).erase p ∧
    Q=newlyVisible (remainingSet S live) ((remainingSet S live).erase p) := by
  have after : CleanTop Z (markBit live p) := by
    intro q hq
    have ne : q≠p := fun eq => act.absent (eq ▸ sub (upperVertices_subset _ (mem_upperChain.mp hq)))
    rw [chain] at hq
    have prev (h : q∈UpperChain S) : markBit live p q=true := by rw [markBit,ite_eq_right ne,clean q h]
    rcases List.mem_append.mp hq with a|a
    · rcases List.mem_append.mp a with b|b
      · exact prev (old ▸ List.mem_append_left _ b)
      exact lit q b
    exact prev (old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ a))
  have change : remainingSet Z (markBit live p)=(remainingSet S live).erase p := by
    rw [←remaining_delete act live]
    ext q
    simp only [remainingSet,Finset.mem_filter]
    exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨keep q h.1 h.2,h.2⟩⟩
  have del : Removal (fun _ => true) (remainingSet S live) ((remainingSet S live).erase p) p :=
    ⟨Finset.erase_subset .., Finset.notMem_erase _ _, fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  have final_ := del.splice (clean.exact.trans old)
  have answer := ((congrArg UpperChain change.symm).trans (after.exact.trans chain)).symm.trans final_
  exact ⟨after,change,List.append_cancel_left (List.append_cancel_right answer)⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
