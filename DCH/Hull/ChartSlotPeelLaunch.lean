module

public import DCH.Hull.ChartSlotPeelBindPacked
import Mathlib.Tactic

/-! From a represented family to a reusable, costed two-manager controller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

def launch : Descent.Program := .seq 0 extract Bind.call
def time (X : List Cell) (bs : List Bill) := 413*X.length+989+(bs.map Bill.charge).sum
def peak (X : List Cell) (bs : List Bill) := space X bs+2

structure Prepared (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node owner : ℕ) (frame : Rows 6)
    (X Y : List Cell) (l : Block rep) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) (u : Machine) (K : Rows 9) (w : Rows 6)
    (last : ℕ → ℕ) (bs : List Bill) : Prop where
  start : Lift.Start (small u) w frame K last
  kept : Kept H m mate K w last
  preserved : Bind.Saved s u
  run : launch.Runs s u (time X bs) (s.size+peak X bs)
  phases : ∃t J k next leaf,
    extract.Runs s t (charge X bs) (s.size+space X bs) ∧
    Split hs ranks d node leaf frame X Y l s H m mate t J k next bs ∧
    Bind.call.Runs t u (154*Y.length+268) u.size ∧
    Bind.Result d (Bind.window (Bind.prepared t) J) (Bind.window u K) Y owner node ∧
    u.size=t.size+2

theorem launch_runs (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (root : s.reg 4=.ptr node) :

    ∃u K w last Y owner bs,
      Prepared hs ranks d node owner frame X Y l s H m mate u K w last bs := by
  obtain ⟨t,J,k,next,Y,leaf,bs,run,res⟩ := extract_runs tree joined ok closed root
  have live : node∈J.keys := by
    obtain ⟨_,_,lower,_⟩ := res.lower
    exact read_live lower.current.thread.forward.1
  obtain ⟨u,w,K,last,owner,place,initial,kept,saved,result,delta⟩ :=
    Bind.call_runs res.ok res.closed res.book res.hull res.locator res.root live
  have compose := Routine.seq_runs 0 run place
  have len := res.balance.2.1
  have end_ := run.output_size
  obtain ⟨a,b,c,e,f⟩ := saved
  exact ⟨u,K,w,last,Y,owner,bs,initial,res.kept.trans kept,
    ⟨a.trans (res.safe _ (by simp)),b.trans (res.safe _ (by simp)),
      c.trans (res.safe _ (by simp)),e.trans (res.safe _ (by simp)),
      f.trans (res.safe _ (by simp))⟩,
    compose.mono (by unfold time charge;omega) (by unfold peak;omega),
    t,J,k,next,leaf,run,res,place,result,delta⟩

variable {area : Rows 6} {last : ℕ → ℕ}
variable (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
include h

theorem Prepared.invoice :
    time X bs+(bs.map Bill.reserve).sum≤413*X.length+989+(bs.map Bill.credit).sum := by
  obtain ⟨_,_,_,_,_,_,res,_⟩ := h.phases
  have fee := res.invoice
  unfold time
  unfold charge at fee
  omega

theorem Prepared.orders : Y.map Cell.point=UpperChain l.lines ∧
    bs.map Bill.point=UpperChain l.lines ∧ bs.length=X.length ∧ Y.length=X.length := by

  obtain ⟨_,_,_,_,_,_,res,_⟩ := h.phases
  exact ⟨res.hull.points.trans (JoinDelete.upperChain_vertices _),res.order,
    res.balance.1,res.balance.2.1⟩

theorem Prepared.routing (tree : Family hs ranks ∅ d H l node X)
    (third : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines)
    (earlier : Site.Earlier d H l.lines r.lines (fun _ => [])) :
    Route hs ranks d owner node i l r Y B (Bind.window u K) (fun _ => []) := by
  obtain ⟨_,_,_,_,_,_,res,_,stage,_⟩ := h.phases
  exact res.activate third sep ⟨res.empty tree third earlier,by simp⟩ rfl stage

theorem Prepared.other (other : Family hs ranks ∅ d H r i A) (sep : Disjoint r.lines l.lines) :
    Family hs ranks ∅ d K r i A := by
  obtain ⟨_,_,_,_,_,_,res,_,stage,_⟩ := h.phases
  exact stage.changed.tree (res.other other sep)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
