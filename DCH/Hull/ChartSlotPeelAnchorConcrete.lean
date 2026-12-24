module

public import DCH.Hull.ChartSlotPeelAnchorState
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
theorem Invoked.project (call : run_)
    (a : χ∈bank.paper.base.support) (b : χ∈ans.state.base.support)
    (old : phi (image bank χ a)=Books.potential bank.paper)
    (renew : phi (image ⟨ans.state,links⟩ χ b)=Books.potential ans.state) :
    Concrete D s (image bank χ a) book.locate dir l r A B es I start d p L W Z
      (image ⟨ans.state,links⟩ χ b) (afterBook_).locate t loc
      (charge L.length ans) (occupancy s bank L.length ans) := by
  refine ⟨current call.initial call.prior a,call.legal,?_,call.result,call.owned,?_,?_,call.space⟩
  · obtain ⟨_,raw,added,k,exec,same,order,time_,peak_,_,_⟩ :=
      Books.project_update call.prior.ready call.legal call.manager b
    obtain ⟨u,go,test,run⟩ := call.trace.action
    have emitted := (Books.replace_correct call.prior.ready call.legal call.manager).2.1
    refine ⟨u,raw,added,k,go,test,run.packet,exec,same,order.trans emitted,?_,?_,?_⟩
    · rw [order];exact run.project a b
    · rw [charge,Port.clock,←time_,requestTime,order]
    · rw [occupancy,Port.peak,requestPeak,occupied_eq,occupied_eq,order]
      change _=s.size+(raw.peak+added+25*bank.paper.base.volume+64*k)+
        3*Books.ops.space bank.paper+3*Books.ops.space ans.state+240+126*L.length+
        94*ans.output.length+11*L.length+10
      rw [peak_]
  · obtain ⟨xs,ys,stored,owned,_⟩ := call.children
    exact ⟨_,_,current stored call.routing b,owned⟩
  rw [old,renew];exact call.paid

theorem Invoked.projections (call : run_) :
    ∀ᶠ c in arena_,∃a : c∈bank.paper.base.support,∃b : c∈ans.state.base.support,
      Concrete D s (image bank c a) book.locate dir l r A B es I start d p L W Z
        (image ⟨ans.state,links⟩ c b) (afterBook_).locate t loc
        (charge L.length ans) (occupancy s bank L.length ans) := by
  filter_upwards [credits bank,credits ⟨ans.state,links⟩] with c entry exit
  obtain ⟨a,old⟩ := entry
  obtain ⟨b,renew⟩ := exit
  exact ⟨a,b,call.project a b old renew⟩

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
