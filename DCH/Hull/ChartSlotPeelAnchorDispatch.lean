module

public import DCH.Hull.ChartSlotPeelAnchorRelay
import Mathlib.Tactic

/-! Read either side from the actual caller cell and return the updated anchored representation. -/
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
structure Dispatch (bank : Port.Store) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (ans : CallResult ResidentState) (links : Table ans.state) (t : Local) : Prop where
  action : ∃u,(openSlot.code 0).Runs s u 7 s.size ∧
    (Comparison.equal 2 3).target u=some d ∧ Action bank u d id L ans links t

structure Invoked (D : Physical.Directory) (s : Local) (bank : Port.Store) (book : LocatorTable)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (I : Inputs) (start : Point → ℕ)
    (d : Bool) (p : Point) (L : List Point) (W Z : List Cell)
    (ans : CallResult ResidentState) (links : Table ans.state) (t : Local) (loc : Point → ℕ) :
    Prop where
  initial : Stored D dir l r A B I start s.heap
  prior : Good bank I start book
  legal : LegalReplace I d p L
  manager : Books.ops.replace bank.paper d (book.locate p) L ans
  trace : Dispatch bank s d (book.locate p) L ans links t
  routing : Good ⟨ans.state,links⟩ (I.replace d p L) loc (Symbolic.successor bank.paper.base book I (I.replace d p L) ans.state.base)
  result : ArenaResult D s t dir l r A B es I d p L start loc
  owned : OutputOwned s t dir l r A B es
  children : ∃xs ys,Stored D dir l r xs ys (I.replace d p L) loc t.heap ∧ Anchors t.heap xs ys W Z ∧
      Transfer D t.heap (I.report (I.replace d p L)) (t.reg 0) (publicTable loc t.heap) (Stored D dir l r xs ys (I.replace d p L) loc) ∧
      PrivateChange s.heap A B xs ys I (I.replace d p L) start loc

theorem runs (prior : Good bank I start book)
    (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (align_ : ∀q∈(A++B).map Cell.point,locate es q=start q)
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (start p)))
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : exclusive (I.replace d p L)) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (positions : ArenaEdit.Positions s A B W Z p d L) :
    ∃ans links t loc,Invoked D s bank book dir l r A B es I start d p L W Z ans links t loc := by
  obtain ⟨ans,manager⟩ := Books.replace_total prior.ready legal
  have arg := align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := openSlot_exec ready eq slot
    (by rw [arg];exact entry) legal away
  have saved : u.reg 8=s.reg 8 := by
    obtain ⟨last,_,run⟩ := (openSlot.sound 0 open_).1
    exact trace_reg 8 run (by decide +kernel)
  have pos : ArenaEdit.Positions u A B W Z p d L := by
    obtain ⟨stable,Y,end_,pts,incl,hd,links⟩ := positions
    exact ⟨heap ▸ stable,Y,end_,pts,incl,saved.trans hd,heap ▸ links⟩
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨links,t,loc,body,good,out,issued,more⟩ :=
    repair_run (s:=u) prior (heap ▸ initial) ready (heap.trans eq) align_ (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal gone away dis pos private_ cut manager
  have size : u.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  refine ⟨ans,links,t,loc,initial,prior,legal,manager,
    ⟨u,(openSlot.sound 0 open_).1,test,body⟩,good,
    ⟨size ▸ out.size,out.stable,out.valid,out.output,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [←heap];exact out.resident
  · rw [←heap];exact out.coords
  · rw [←heap];exact out.headers
  · rw [←heap];exact out.frame
  · unfold OutputOwned;rw [←heap];exact issued
  · rw [←heap];exact more

end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
