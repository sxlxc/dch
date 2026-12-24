module

public import DCH.Hull.ChartSlotPeelAnchorConcrete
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

open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))
structure Cold (D : Physical.Directory) (s : Local) (dir l r : ℕ)
    (A B : List Cell) (I : Inputs) (loc : Point → ℕ) (q : Image χ) (ticks high : ℕ) : Prop where
  input : ∃v : Local,(readHeads.code 0).Runs s v 4 s.size ∧ v.heap=s.heap ∧
    Port.input v.heap (v.reg 0) I.left ∧ Port.input v.heap (v.reg 1) I.right
  trace : ∃(raw : CallResult (Symbolic.Concrete χ)) (k : ℕ),
    (Specialized.ops χ).create I.left I.right raw ∧
    Books.Built χ I raw q.records k ∧ raw.state=q.manager ∧
    (let z := openLinks χ q.manager ⟨s.reg,s.heap⟩ I raw.output
     z.ret=(I.visible.map loc,q.channels) ∧ z.time≤64*RimDelete.count I+74) ∧
    ticks=4+(18*RimDelete.count I+12)+(raw.time+k)+(64*RimDelete.count I+74) ∧
    high=raw.peak+occupied q+64*k+3*occupied q+120*(1+RimDelete.count I)
  ready : Current D s dir l r A B I loc q (Tie.Book.first I)
  paid : ticks+phi q≤rate Books.rate*(1+RimDelete.count I)
  peak : high≤capacity Books.rate*(1+RimDelete.count I)

theorem Opened.project (act : Opened s I loc ans links)
    (stored : Stored D dir l r A B I loc s.heap) (m : χ∈ans.state.base.support)
    (eq : phi (image ⟨ans.state,links⟩ χ m)=Books.potential ans.state) :
    Cold D s dir l r A B I loc (image ⟨ans.state,links⟩ χ m)
      (startCost (RimDelete.count I) ans) (startPeak (RimDelete.count I) ans) := by
  refine ⟨act.input,?_,current stored act.channels m,by rw [eq];exact act.bound.1,act.bound.2⟩
  obtain ⟨a,b,k,run,time,room⟩ := act.manager
  obtain ⟨_,create⟩ := (run χ m).1
  refine ⟨_,_,create,(run χ m).2.1,rfl,act.fields χ m,?_,?_⟩
  · rw [startCost,time]
  rw [startPeak,room,occupied_eq];rfl

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
