module

public import DCH.Hull.ChartSlotPeelAnchorOpen
public import DCH.Merger.Machine.ScanPivotNativePortConcrete
import Mathlib.Tactic

/-! Each admitted finite manager executes the same anchored call. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {W Z Y : List Cell} {end_ : Word}

namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)



namespace Zig.Port.Anchor
open March Trim
variable {t : Local}
open PaperReplace PaperReplace.Direct
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {bank : Port.Store} {book : LocatorTable} {ans : CallResult ResidentState}
  {links : Table ans.state}
local notation "afterBook_" => (Symbolic.successor bank.paper.base book I target_ ans.state.base)

open Compact.Init

open RimDelete (visible_count count_delta)
local notation "run_" => Invoked D s bank book dir l r A B es I start d p L W Z ans links t loc

variable {χ : Specialized.Setting}
theorem Opened.bound (act : Opened s I loc ans links) :
    startCost (RimDelete.count I) ans + Books.potential ans.state ≤
      rate Books.rate*(1+RimDelete.count I) ∧
    startPeak (RimDelete.count I) ans ≤ capacity Books.rate*(1+RimDelete.count I) := by
  obtain ⟨ready,_,cost,space⟩ :=
    Books.create_correct (Symbolic.Rep.legal act.channels.ready) act.manager
  have limit := Books.live_bound ready
  rw [Nat.add_assoc 1] at cost space limit
  rw [startCost,startPeak,rate,capacity,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,RimDelete.count]
  constructor <;> omega

structure Signals (q₀ q₁ : Image χ) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (output : List ℕ) (t : Local) : Prop where
  entry : Entry q₀ (s.reg 0) L id false
  stores : ∃w m : Memory,∃ids : List ℕ,
    (ArenaEdit.indexed d).Runs s ⟨w.regs,w.heap⟩ (48*L.length+86) (s.size+2*L.length) ∧
    (let z := newLinks χ q₀.manager q₁.manager q₀.channels w d L output
     z.ret=(ids,q₁.channels) ∧ z.time≤71*L.length+26*output.length+23) ∧
    Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((output.length+1)*fee) ∧
    deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost output.length)
       (w.heap.keys.card+output.length)

theorem Action.project {id : ℕ} (act : Action bank s d id L ans links t)
    (a : χ∈bank.paper.base.support) (b : χ∈ans.state.base.support) :
    Signals (image bank χ a) (image ⟨ans.state,links⟩ χ b) s d id L ans.output t := by
  obtain ⟨w,m,ids,first,fields,_,repair,publish⟩ := act.stores
  obtain ⟨_,eq⟩ := fields χ b
  exact ⟨act.query.entry a,w,m,ids,first,eq,repair,publish⟩

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
