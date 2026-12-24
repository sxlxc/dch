module

public import DCH.Hull.ChartSlotPeelAnchorBudget
public import DCH.Merger.Machine.ScanPivotNativePortCreate
import Mathlib.Tactic

/-! Activate a manager on a previously constructed arena. Read both private source chains through the directory before attaching the new locator fields. -/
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
def readHeads : Script 10 9 := ops [.read 9 3 0,.read 9 4 1]

def startCost (n : ℕ) (ans : CallResult ResidentState) :=
  4+(18*n+12)+ans.time+(64*n+74)

def startPeak (n : ℕ) (ans : CallResult ResidentState) :=
  ans.peak+3*Books.ops.space ans.state+120*(1+n)

structure Opened (s : Local) (I : Inputs) (loc : Point → ℕ)
    (ans : CallResult ResidentState) (links : Table ans.state) : Prop where
  input : ∃v : Local,(readHeads.code 0).Runs s v 4 s.size ∧ v.heap=s.heap ∧
    Port.input v.heap (v.reg 0) I.left ∧ Port.input v.heap (v.reg 1) I.right
  manager : Books.ops.create I.left I.right ans
  fields : Begin ⟨s.reg,s.heap⟩ I ans links (I.visible.map loc)
  channels : Good ⟨ans.state,links⟩ I loc (Symbolic.table ans.state.base (Tie.Book.first I))

theorem open_stored (initial : Stored D dir l r A B I loc s.heap)
    (dis : exclusive I) (home : s.reg 9=.ptr dir) :
    ∃ans links,Opened s I loc ans links := by
  obtain ⟨reg,ok⟩ := initial.1.index
  have st : Staged ⟨s.reg,s.heap⟩ I dir l r A B loc I.visible :=
    ⟨ok.legal,⟨home,ok.roots.leftHeader,ok.roots.rightHeader,
      ok.roots.leftSource,ok.roots.rightSource⟩,
      ok.directory,ok.left,ok.right,ok.unique,ok.reserved,ok.uniqueHandle,ok.separate,
      ok.privateHeaders,ok.refs,fun _ _ => id⟩
  obtain ⟨ans,manager⟩ := Books.create_total ok.legal
  obtain ⟨links,begin_,good⟩ := start_good st dis manager
  let v := (s.put 0 (.ptr l)).put 1 (.ptr r)
  obtain ⟨row,lk,a⟩ := Option.map_eq_some_iff.mp st.roots.leftHeader
  have b : row 4=.ptr r := by simpa [FingerTree.Code.read,lk] using st.roots.rightHeader
  have read : readHeads.exec s=some v := by
    simp [v,readHeads,ops,Script.exec,Atom.exec,Store.put,home,lk,a,b]
  refine ⟨ans,links,⟨v,(readHeads.sound 0 read).1,rfl,?_,?_⟩,manager,begin_,good⟩
  · exact Port.input_chain (D:=D) st.roots.leftSource rfl st.left
      (fun _ hx => initial.1.bases _ (List.mem_append_left _ hx))
  exact Port.input_chain (D:=D) st.roots.rightSource rfl st.right
    (fun _ hx => initial.1.bases _ (List.mem_append_right _ hx))

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
