module

public import DCH.Hull.ChartSlotPeelAnchorSignals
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
structure Current (D : Physical.Directory) (s : Local) (dir l r : ℕ)
    (A B : List Cell) (I : Inputs) (loc : Point → ℕ)
    (q : Image χ) (name : Point → ℕ) : Prop where
  stored : Stored D dir l r A B I loc s.heap
  fits : I.points⊆χ.domain
  exclusive : exclusive I
  payload : Bound χ q.manager I name loc q.channels
  books : Books.Own q.manager.core.raw q.records
  resident : q.manager.size + (Books.live q.manager.core.raw q.records -
    q.manager.core.raw.store.size) ≤ occupied q
  pointers : RimDelete.count I+I.visible.length≤2*occupied q
  live : occupied q≤Books.rate*(1+I.left.length+I.right.length)

theorem current (st : Stored D dir l r A B I loc s.heap)
    (ok : Good bank I loc book) (a : χ∈bank.paper.base.support) :
    Current D s dir l r A B I loc (image bank χ a) book.locate := by
  refine ⟨st,(Symbolic.Rep.members ok.ready χ a).1,ok.disjoint,ok.attached χ a,
    bank.paper.owns χ a,?_,?_,?_⟩
  · rw [occupied_eq];exact Books.occupied _ _ _
  · rw [occupied_eq];exact ok.charge
  · rw [occupied_eq];exact Books.live_bound ok.ready

structure Concrete (D : Physical.Directory) (s : Local) (q₀ : Image χ) (name : Point → ℕ)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (I : Inputs) (start : Point → ℕ)
    (d : Bool) (p : Point) (L : List Point) (W Z : List Cell)
    (q₁ : Image χ) (nextName : Point → ℕ) (t : Local) (loc : Point → ℕ) (ticks high : ℕ) :
    Prop where
  initial : Current D s dir l r A B I start q₀ name
  legal : LegalReplace I d p L
  trace : ∃(u : Local) (raw : CallResult (Symbolic.Concrete χ)) (added work : ℕ),
    (openSlot.code 0).Runs s u 7 s.size ∧
    (Comparison.equal 2 3).target u=some d ∧
    ReadPacket u.heap (u.reg 1) L (18*L.length+2) ∧
    Books.Tracked χ q₀.manager q₀.records d (name p) L raw added q₁.records work ∧
    raw.state=q₁.manager ∧ raw.output=(I.report (I.replace d p L)).map nextName ∧
    Signals q₀ q₁ u d (name p) L raw.output t ∧
    ticks=requestTime L.length raw.output.length raw.time added work+11*L.length+10 ∧
    high=requestPeak s q₀ q₁ L.length raw.output.length raw.peak added work+11*L.length+10
  result : ArenaResult D s t dir l r A B es I d p L start loc
  owned : OutputOwned s t dir l r A B es
  children : ∃xs ys,Current D t dir l r xs ys (I.replace d p L) loc q₁ nextName ∧
    Anchors t.heap xs ys W Z
  paid : ticks+phi q₁≤phi q₀+rate Books.rate*(1+L.length+(I.report (I.replace d p L)).length)
  peak : high≤s.size+capacity Books.rate*(1+RimDelete.count I+L.length)

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
