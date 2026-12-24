module

public import DCH.Hull.ChartSlotPeelAnchorSession
import Mathlib.Tactic

/-! The same public handles reach the next indexed call, including past edits on the other side. -/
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

open History
theorem Available.replace (input : Available D h s bank book dir l r A B I start)
    (slot : s.reg 0=.ptr i)
    (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : exclusive (I.replace d p L)) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (positions : ArenaEdit.Positions s A B W Z p d L) :
    ∃ans : CallResult ResidentState,∃links : Table ans.state,∃t loc es C E,
      Invoked D s bank book dir l r A B es I start d p L W Z ans links t loc ∧
      Continued D h dir l r s t A B C E W Z I target_ start loc
        ⟨ans.state,links⟩ (Symbolic.successor bank.paper.base book I target_ ans.state.base) ∧
      charge L.length ans+Books.potential ans.state ≤
        Books.potential bank.paper+rate Books.rate*(1+L.length+(fresh_).length) ∧
      occupancy s bank L.length ans ≤ s.size+capacity Books.rate*(1+RimDelete.count I+L.length) ∧
      ∀ᶠ c in arena_,∃a : c∈bank.paper.base.support,∃b : c∈ans.state.base.support,
        Concrete D s (image bank c a) book.locate dir l r A B es I start d p L W Z
          (image ⟨ans.state,links⟩ c b)
          (Symbolic.successor bank.paper.base book I target_ ans.state.base).locate t loc
          (charge L.length ans) (occupancy s bank L.length ans) := by
  obtain ⟨_,_,ready,names⟩ := input.session.resident.1.expose
  obtain ⟨ans,links,t,loc,call⟩ := runs input.ready input.session.resident ready rfl names
    slot entry.field packet legal gone away dis private_ positions
  obtain ⟨C,E,next⟩ := call.proceed input.session ready names
  exact ⟨_,_,_,_,_,_,_,call,next,call.paid,call.space,call.projections⟩

theorem activate (initial : Session D h s.heap dir l r A B I loc)
    (dis : exclusive I) (home : s.reg 9=.ptr dir) :
    ∃ans : CallResult ResidentState,∃links : Table ans.state,Opened s I loc ans links ∧
      Available D h s ⟨ans.state,links⟩ (Symbolic.table ans.state.base (Tie.Book.first I))
        dir l r A B I loc ∧
      startCost (RimDelete.count I) ans + Books.potential ans.state ≤
        rate Books.rate*(1+RimDelete.count I) ∧
      startPeak (RimDelete.count I) ans ≤ capacity Books.rate*(1+RimDelete.count I) ∧
      ∀ᶠ c in arena_,∃m : c∈ans.state.base.support,
        Cold D s dir l r A B I loc (image ⟨ans.state,links⟩ c m)
          (startCost (RimDelete.count I) ans) (startPeak (RimDelete.count I) ans) := by
  obtain ⟨ans,links,act⟩ := open_stored initial.resident dis home
  refine ⟨ans,links,act,⟨initial,act.channels⟩,act.bound.1,act.bound.2,?_⟩
  filter_upwards [credits ⟨ans.state,links⟩] with c eq
  obtain ⟨m,paid⟩ := eq
  exact ⟨m,act.project initial.resident m paid⟩

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
