module

public import DCH.Hull.ChartSlotCompanionInputs
import Mathlib.Tactic

/-! Neither the bottom replacement nor any higher ascent changes the extractor-owner pointer in field four. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

def Anchor (H J : Rows 9) (node : ℕ) :=
  ∃i,FingerTree.Code.read H node 4=some (.ptr i) ∧ FingerTree.Code.read J node 4=some (.ptr i)

theorem turn_anchor {level : Grove.Layer hs ranks d p H} {bad : List Point}
    (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=0) level w mid dst bad) :
    Anchor K dst.heap node := by
  obtain ⟨_,a,t,b,u,e,X,Y,P,Q,U,V,loc,name,lo,up,pre,post,lhs,rhs,R,
    _,_,_,res,_,_,_,_,put,scan,_,_,_⟩ := call.toWent.cache_pair
  have ready := (kept_roots res put scan call.scratch).2
  rw [←(call.outer rfl).1,←(call.outer rfl).2]
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,level.pair.parent.data,rfl⟩,
    Option.map_eq_some_iff.mpr ⟨_,ready.data,rfl⟩⟩

theorem climbed_anchor (route : Climbed hs ranks d p H node x S n T mid dst xs work)
    (one : n=0 → Anchor H mid.heap node) :
    Anchor H dst.heap node := by
  induction route with
  | done => exact one rfl
  | more _ call _ ih =>
    apply ih
    rintro rfl
    exact turn_anchor call.choose_spec

theorem bottom_anchor (res : Replaced hs ranks d p H node x 0 before after_ L last_ S) :
    Anchor H L node := by
  obtain ⟨a,done_⟩ := res.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := done_.result.path.records
  have stored := snd.keptHead last_.scene.other_side last_.scene.index List.mem_cons_self 4
    (.inr (by decide))
  have go := res.trace
  cases go with
  | halt scene =>
    have data : FingerTree.Code.read H scene.root 4=some (.ptr scene.leaf) :=
      Option.map_eq_some_iff.mpr ⟨_,scene.pair.parent.data,rfl⟩
    exact ⟨_,data,stored.trans data⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
