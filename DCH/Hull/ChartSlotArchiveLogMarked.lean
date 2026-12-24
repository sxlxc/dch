module

public import DCH.Hull.ChartSlotGroveDeferredInvoice
public import DCH.Hull.ChartSlotArchiveLogInvoice
import Mathlib.Tactic

/-! Attach reclamation records to the same visible deletion that updates the forest. -/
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

open Cleanup (Flags Bill Logged)
variable {b : Bill} {bs : List Bill} {r : Block rep}

theorem Cleanup.Logged.archived
    (run : Logged hs m.keys dir node p v.data.live s H X
      (past (Slot.target v p live)) t J r b bs)
    (prior : ArchivedForest v past dir db m H)
    (ptr : (content m db (Slot.target v p live)).block=.ptr node)
    (big : 256≤j) :
    ArchivedForest (v.erase p big live).ret
      (Function.update past (Slot.target v p live) r) dir db m J := by
  have lines : removedLines v p live=(past (Slot.target v p live)).lines ∩ v.data.live :=
    prior.1.live _ (Slot.target_active v p live)
  have post := prior.1.restore p big live r (run.tally.1.trans (Finset.erase_subset ..))
    (by rw [lines,←run.tally.2.1];ext q;simp only [Finset.mem_inter,Finset.mem_erase];
        have absent : p∉r.lines := fun h => (Finset.mem_erase.mp (run.tally.1 h)).1 rfl
        grind)
    run.weight (by rw [lines];exact run.clean)
  refine ⟨post,?_⟩
  intro k hk
  rw [(erase_order v p big live).1] at hk
  by_cases eq : k=Slot.target v p live
  · subst k
    obtain ⟨Y,tree,_⟩ := run.covered
    rw [Function.update_self]
    exact ⟨run.present,node,Y,ptr,tree⟩
  rw [Function.update_of_ne eq]
  obtain ⟨present,i,Y,addr,tree⟩ := prior.2 _ hk
  exact ⟨present,i,Y,addr,run.other tree (prior.1.apart _ hk _ (Slot.target_active v p live) eq)⟩

open Merger.Physical (Extends)

set_option maxRecDepth 4096 in
theorem ArchivedForest.logged_runs (prior : ArchivedForest v past dir db m H)
    (entered : Lift.Owner.Positive v p big live db m H dir s)
    (ok : Descent.Ready s H mate w frame) (closed : Lift.Closed H)
    (markers : Flags dir H mate w frame v.data.live ((past (Slot.target v p live)).lines.erase p)) :
    let u := Slot.target v p live
    let a := (v.erase p big live).ret
    let report := Lift.Owner.revealed v p live
    ∃node x X t k J next Y a_,∃r : Block rep,∃b : Bill,∃bs : List Bill,
      Cleanup.logged.Runs (Cleanup.ledger s .nil) (Cleanup.ledger t a_) (Cleanup.time report b bs+34*bs.length) (s.size+Cleanup.space report b bs+bs.length) ∧
      Cleanup.ProtectedLog J k next a_ (bs.map Bill.point).reverse ∧
      s.reg 1=.ptr node ∧ s.reg 2=.ptr (Merger.Physical.Cell.addr x) ∧
      Descent.Ready t J next k frame ∧ Lift.Kept H w mate J k next ∧ Lift.Closed J ∧
      Logged hs m.keys dir node p v.data.live s H X (past u) t J r b bs ∧
      ArchivedForest a (Function.update past u r) dir db m J ∧
      At dir H (removedLines v p live) node X ∧
      At dir J ((removedLines v p live).erase p) node Y ∧
      (∀y∈X,y.point≠p → y∈Y) ∧
      (∃L,Extends L J ∧ Upward.External dir L J report (t.reg 2)) ∧
      Window dir p (removedLines v p live) node (Upward.output t J) ∧
      t.reg 8=.nil ∧ Hands s t ∧
      (r.lines \ v.data.live).card+bs.length=(tombstones v past u).card ∧
      Cleanup.time report b bs+((b::bs).map Bill.reserve).sum ≤
        ((b::bs).map Bill.credit).sum+88*report.length+298 := by
  let u := Slot.target v p live
  have active := Slot.target_active v p live
  obtain ⟨node,X,ptr,tree,before,_⟩ := prior.read active
  obtain ⟨q,x,pre,post,cells,pt,_,root,arg⟩ := entered.entered.cell
  have same : q.cells=X := Lift.Owner.same_root q (before.rootAt ptr) rfl rfl
  have hx : x∈X := by rw [←same,cells];simp
  have step : 1<(past u).weight :=
    (Lift.Owner.rank_positive v p live entered.higher).trans_eq (prior.1.mass _ active)
  have lines : removedLines v p live=(past (Slot.target v p live)).lines ∩ v.data.live :=
    prior.1.live _ active
  have hull : UpperChain (past u).lines=UpperChain ((past u).lines ∩ v.data.live) :=
    (prior.1.hull _ active).symm.trans (congrArg UpperChain lines)
  obtain ⟨t,J,k,next,r,b,bs,a_,run,records,ready,kept,closed_,receipt⟩ :=
    Cleanup.logged_runs tree step hx pt ok closed entered.entered.base arg hull markers
  have root_ := root.trans (q.handle.symm.trans ptr)
  obtain ⟨Y,after_,survived⟩ := receipt.after
  have report := receipt.report
  have output := receipt.output
  have charge := receipt.invoice
  rw [←lines] at after_ run report output charge
  have left : (past u).lines.erase p \ v.data.live=tombstones v past u := by
    ext a
    simp only [tombstones,Finset.mem_sdiff,Finset.mem_erase]
    grind
  refine ⟨node,x,X,t,k,J,next,Y,a_,r,b,bs,run,records,root_,arg,ready,kept,closed_,receipt,
    receipt.archived prior ptr big,before,after_,survived,report,output,receipt.clear,receipt.saved,
    ?_,charge⟩
  exact receipt.tally.2.2.trans (congrArg Finset.card left)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
