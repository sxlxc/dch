module

public import DCH.Hull.ChartSlotPeelAnchorCold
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
structure Available (D : Physical.Directory) (h : Storage) (s : Local) (bank : Port.Store)
    (book : LocatorTable) (dir l r : ℕ) (A B : List Cell) (I : Inputs)
    (start : Point → ℕ) : Prop where
  session : Session D h s.heap dir l r A B I start
  ready : Good bank I start book

structure Continued (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (s t : Local) (A B C E W Z : List Cell) (I J : Inputs)
    (start loc : Point → ℕ) (next : Port.Store) (book' : LocatorTable) : Prop where
  nextCall : Available D h t next book' dir l r C E J loc
  anchors : Anchors t.heap C E W Z
  stable : ∀q∈I.points,loc q=start q
  preserves : ∀q∈I.points,∀j,Published s.heap dir l r A B I start q j →
    Published t.heap dir l r C E J loc q j
  output : ((I.report J).map loc).map (peek t.heap)=(I.report J).map some
  packet : Transfer D t.heap (I.report J) (t.reg 0) (publicTable loc t.heap)
    (Stored D dir l r C E J loc)
  frame : ∀j∈s.heap.keys,External dir l r A B I start j → t.heap.lookup j=s.heap.lookup j

theorem Invoked.proceed (call : run_) (session : Session D h s.heap dir l r A B I start)
    (ready : Ready m I dir l r A B es)
    (names : ∀q∈(A++B).map Cell.point,locate es q=start q) :
    ∃C E,Continued D h dir l r s t A B C E W Z I target_ start loc
      ⟨ans.state,links⟩ afterBook_ := by
  obtain ⟨C,E,stored,anchors,packet,change⟩ := call.children
  have out := call.result
  have frame (j) (hj : j∈s.heap.keys) (off : External dir l r A B I start j) :
      t.heap.lookup j=s.heap.lookup j :=
    out.frame _ hj (External.actual ready names off)
  have preserve q (hq : q∈I.points) j (at_ : Published s.heap dir l r A B I start q j) :
      Published t.heap dir l r C E target_ loc q j := by
    have live := Retained.read_live at_.field
    refine ⟨at_.external.preserve live change,?_⟩
    rw [out.stable _ hq,FingerTree.Code.read,frame j live at_.external]
    exact at_.field
  refine ⟨C,E,⟨⟨stored,?_,?_,?_⟩,call.routing⟩,anchors,out.stable,preserve,out.output,packet,frame⟩
  · intro j row lk
    have old := Finmap.mem_of_lookup_eq_some lk
    exact (frame j (session.ext.keys old) (session.private_ j old)).trans (session.ext j row lk)
  · intro j hj
    exact (session.private_ _ hj).preserve (session.ext.keys hj) change
  · intro q hq
    by_cases previous : q∈I.visible
    · obtain ⟨j,pub⟩ := session.slots _ previous
      exact ⟨j,preserve _ (upperVertices_subset _ (mem_upperChain.mp previous)) _ pub⟩
    obtain ⟨retained,cells,preserved,_,_,_,pts,refs,fresh⟩ := packet.contents
    have member : q∈fresh_ := List.mem_filter.mpr ⟨hq,by simp [previous]⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pts ▸ member)
    exact ⟨x.addr,external_of_transfer preserved (fresh _ (List.mem_map_of_mem hx)),(refs x hx).2⟩

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
