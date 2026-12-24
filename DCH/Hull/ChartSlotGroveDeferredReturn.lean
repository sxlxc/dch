module

public import DCH.Hull.ChartSlotGroveDeferredPacket
public import DCH.Hull.ChartSlotGroveIndexOthers
public import DCH.Hull.ChartSlotGroveBottomDispatch
import Mathlib.Tactic

/-! When an archived erase surfaces only live points, use the usual physical merger return unchanged. The charged execution restores every archived tree and every surviving public occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word}

open Epoch.Group
open Lift (Visible erased_target target_member erased_live hidden_chain)
open Lift.Owner (chain)
variable {v : Tagged hs hp j} {db : Slot.Table (epochHeight j)} {p : Point}
  {dir : JoinDelete.Physical.Directory} {H : Rows 9}

variable {past : Archived rep j}
  {i : Route (epochHeight j)} {node : ℕ} {X : List Merger.Physical.Cell}

open JoinDelete (closure_eq_of_vertices_live)
open Lift.Owner (removedLines)
variable {big : 256≤j} {live : p∈v.data.live}

open Upward (Shipment)
variable {J : Rows 9} {x : Merger.Physical.Cell} {s t : Descent.Machine} {n work : ℕ}
  {xs : List (Finset Point)} {w frame : Rows 6} {mate : ℕ → ℕ}

theorem Upward.Shipment.archived (receipt : Shipment hs m.keys dir p H node x
    (past (Slot.target v p live)).lines n s t J xs work)
    (prior : ArchivedForest v past dir db m H)
    (ptr : (content m db (Slot.target v p live)).block=.ptr node)
    (restored : ∃Y,Family hs m.keys ∅ dir J ((BlockState.primary hs).erase
      (past (Slot.target v p live)) p).ret node Y)
    (clean : CleanReport v past p live) :
    ArchivedForest (v.erase p big live).ret (updatedArchive v past p live) dir db m J := by
  refine ⟨prior.1.update big clean,?_⟩
  intro k hk
  rw [(erase_order v p big live).1] at hk
  by_cases eq : k=Slot.target v p live
  · subst k
    obtain ⟨Y,tree⟩ := restored
    obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := erasure_report hs _ _ (prior.1.current live)
    rw [updatedArchive,Function.update_self]
    exact ⟨⟨_,hb⟩,node,Y,ptr,tree⟩
  rw [updatedArchive,Function.update_of_ne eq]
  obtain ⟨present,i,Y,addr,tree⟩ := prior.2 _ hk
  exact ⟨present,i,Y,addr,receipt.other_family tree
    (prior.1.apart _ hk _ (Slot.target_active v p live) eq)⟩

open Upward (roundPacket reports prepaid External)
open JoinDelete.ReplyPath (remaining)
open Merger.Physical (Extends)

set_option maxRecDepth 4096 in
theorem ArchivedForest.visible_runs (prior : ArchivedForest v past dir db m H)
    (entered : Lift.Owner.Positive v p big live db m H dir s)
    (ok : Descent.Ready s H mate w frame) (closed : Lift.Closed H)
    (clean : CleanReport v past p live) :
    let u := Slot.target v p live
    let b := (v.erase p big live).ret
    let report := Lift.Owner.revealed v p live
    ∃node x X n t k J next xs time Y,roundPacket.Runs s t time
      (s.size+14*Upward.reports p xs+2*report.length) ∧
      s.reg 1=.ptr node ∧ s.reg 2=.ptr (Merger.Physical.Cell.addr x) ∧
      Descent.Ready t J next k frame ∧ Lift.Kept H w mate J k next ∧ Lift.Closed J ∧
      Shipment hs m.keys dir p H node x (past u).lines n s t J xs time ∧
      ArchivedForest b (updatedArchive v past p live) dir db m J ∧
      At dir H (removedLines v p live) node X ∧
      At dir J ((removedLines v p live).erase p) node Y ∧
      (∀y∈X,y.point≠p → y∈Y) ∧
      (∃L,Extends L J ∧ External dir L J report (t.reg 2)) ∧
      xs.length=n+1 ∧ xs.length<(v.data.frame.epoch.head.blocks.get u).weight ∧
      time+7000*remaining p xs+13944*report.length ≤ prepaid (past u).lines xs+296 := by
  let u := Slot.target v p live
  have active := Slot.target_active v p live
  obtain ⟨node,X,ptr,tree,before,_⟩ := prior.read active
  obtain ⟨q,x,pre,post,cells,pt,_,root,arg⟩ := entered.entered.cell
  have same : q.cells=X := Lift.Owner.same_root q (before.rootAt ptr) rfl rfl
  have hx : x∈X := by rw [←same,cells];simp
  have step : 1<(past u).weight :=
    (Lift.Owner.rank_positive v p live entered.higher).trans_eq (prior.1.mass _ active)
  obtain ⟨n,t,k,J,next,xs,time,Y,run,ready,kept,closed_,receipt,restored,_,survived,report,len,depth,_,bill⟩ :=
    Prepare.Operand.Index.nested_runs tree step hx pt ok closed entered.entered.base arg
  have root_ := root.trans (q.handle.symm.trans ptr)
  have placed := receipt.archived (big:=big) prior ptr ⟨Y,restored⟩ clean
  have lines : ((BlockState.primary hs).erase (past u) p).ret.lines=(past u).lines.erase p :=
    (BlockState.primary hs).erase_set _ _ (prior.1.current live)
  have view := restored.current
  have published : JoinDelete.newlyVisible (past u).lines ((BlockState.primary hs).erase (past u) p).ret.lines =
      Lift.Owner.revealed v p live := by
    rw [lines];exact prior.1.packet_eq clean
  have after : At dir J ((removedLines v p live).erase p) node Y := by
    have points := view.hull.points.trans
      ((congrArg UpperChain lines).trans (prior.1.packet_iff.mp clean))
    exact ⟨view.thread,⟨view.hull.chain,points,view.hull.handles⟩,view.count,view.vertical⟩
  unfold u at published
  rw [published] at run report bill
  exact ⟨node,x,X,n,t,k,J,next,xs,time,Y,run,root_,arg,ready,kept,closed_,receipt,placed,
    before,after,survived,report,len,depth.trans_eq (prior.1.mass _ active).symm,bill⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
