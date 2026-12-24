module

public import DCH.Merger.Machine.ScanPivotBorder
import Mathlib.Tactic

/-! Bring both linked indices through input padding and trimming. The published call result keeps the original locator table, and the extra clock is exactly the number of ticks in the two index constructions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))


open EqualityIndex.Pivot.Shared.Incremental


namespace Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {U : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length
variable {old_ : State f} {loc : LocatorTable} {r : CallResult (State f)}
  {before after k : ℕ}

def Loaded (f : Rim.Frame) (I : Inputs) (r : CallResult (State f)) (work n : ℕ) :=
  (enter f I).ret=f.pad I ∧ ∃b : Builder (f.pad I) false,∃z t i j, PairBuild b z t i j ∧
    r=publish f I b.result ∧ work=r.time+(t-b.time) ∧ n=i+j

theorem Loaded.project (built : Loaded f I r k after) : (ops f).create I.left I.right r := by
  obtain ⟨entry_,b,_,_,_,_,run,rfl,_,_⟩ := built
  exact ⟨entry_,b.result,.run b run.run run.valid,rfl⟩

theorem Loaded.available (built : Loaded f I r k after) (d : Bool) :
    r.state.store.Available d after := by
  obtain ⟨_,b,_,_,_,_,run,rfl,_,rfl⟩ := built
  exact run.select d

def linkedStartRate := 6000*rate+pairRate 125*9

private theorem seedCost {a b c k v m n t h u p : ℕ} (orig : t+v≤u*(1+m+n))
    (supp : h+(6000*k+(a+b))≤p*(1+m+n)) :
    t+(h-c)+(6000*v+(a+b))≤(6000*u+p)*(1+m+n) := by
  rw [Nat.add_mul (6000*u),Nat.mul_assoc 6000]
  omega

theorem linked_create (h : f.Suitable R) (ok : Domain R I) :
    ∃r k after loc, Loaded f I r k after ∧ rep r.state I loc ∧ r.output=I.visible.map loc.locate ∧
      k+linkedBalance r.state after ≤ linkedStartRate*(1+I.left.length+I.right.length) ∧
      r.peak≤rate*(1+I.left.length+I.right.length) := by
  obtain ⟨b,z,t,i,j,run⟩ := create_pair false (h.legal ok.within ok.legal)
    (ok.geometry h).1 (ok.geometry h).2 (h.cover ok.within ok.gp ok.ex false).1
  let ans := publish f I b.result
  have exec : Loaded f I ans (ans.time+(t-b.time)) (i+j) :=
    ⟨(entry f I).1,b,z,t,i,j,run,rfl,rfl,rfl⟩
  obtain ⟨loc,valid,output,paid,peak⟩ := create_correct h ok exec.project
  have supp := (run.work 125).trans (lift_bound f I _)
  exact ⟨ans,_,_,loc,exec,valid,output,seedCost (c:=b.time) paid supp,peak⟩

end Bordered

end Direct
end DCH.Merger.Physical.PaperReplace
