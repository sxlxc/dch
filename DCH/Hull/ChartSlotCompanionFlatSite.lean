module

public import DCH.Hull.ChartSlotCompanionFlatReport
import Mathlib.Tactic

/-! Derive the actual promotion site from the old chart. Convexity of the surviving point set is the geometric condition for using a single lower leaf. -/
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

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

open Grove.Upward (Shipment roundPacket reports prepaid)
open JoinDelete.ReplyPath (remaining)


variable {dst_ : Driver}

variable {obj : Bearing hs ranks d K out root}
  {deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root}

open Paper.Refresh (LowerTree)
open Lift.Companion (launch)
variable {target : Driver} {used : ℕ} {end_ : ExtractorMove.Mem}
local notation "halo" => native (fetch dst_) heap
local notation "delta" => Grove.packet out.lines p


namespace Flat

open Paper.Refresh (Promote.Leaf Promote.Stacks)
open Merger.Physical.SourceSplice (Chain.hasPayload build_chain chain_fields)
open Merger.Physical (Base)
variable {z : Cell} {f₀ : Fin 9}

variable {q}

variable (setup : Setup q m s) (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))

open Paper.Refresh

variable (count : Counted H l)

open Merger.Physical.SourceSplice (shell_same base_not_shell ptr)
variable (index : Grove.Prepare.Operand.Index.Indexed q)

def lowerState (q : Mounted H K d S T A B l r child leaf root) : Tree :=
  ⟨.leaf (q.fork.lower.map Cell.point),0,0⟩

theorem lowerState_eq (canonical : vertexFinset (S∪T)=S∪T) :
    (lowerState q).store=S∪T := by
  simp [lowerState,TraversalState.store,Node.store,q.fork.lowerHull.points,canonical]

include setup ext own count index in
theorem Setup.frame_
    (det : Detached d m.heap pivot.point pivot.addr) (absent : pivot.point∉S∪T)
    (arg : m.reg 2=.ptr pivot.addr) (pkt : Separate d K m.heap ps (m.reg 0)) :
    Promote.Frame d (baseHeap q s) (held q s) root child leaf q.fork.upper q.fork.lower pivot
      true ps (s.reg 0) := by
  have exterior := setup.exterior ext own (i:=root) (.inl rfl)
  have depth := q.kept_depth ext own count index
  obtain ⟨_,_,_,_,_,levels⟩ := q.kept_results ext own count
  obtain ⟨dead_,nr,no⟩ := setup.detached ext own count index det absent
  refine ⟨held_ext,fun _ hi => held_away hi,setup.thread ext own count,q.fork.upperHull.handles,
    fun c hc => (setup.exterior ext own (.inr (.inr (List.mem_map_of_mem hc))) 2).trans (levels c hc),
    setup.return_ ext own arg,(exterior 3).trans depth.left,(exterior 4).trans depth.right,?_,
    dead_,nr,no,?_⟩

  · intro c hc
    rw [(setup.core ext own).horizontal _ _ (by decide)]
    exact depth.directory c hc
  intro low links _
  rw [setup.news]
  exact setup.report ext own count index pkt links

theorem core_eq (canonical : vertexFinset (S∪T)=S∪T) (s : ExtractorMove.Mem) :
    Promote.core s (lowerState q) [] root child leaf q.fork.topDir
      q.fork.upperCache.l q.fork.upperCache.r q.fork.upperCache.a q.fork.upperCache.b
      q.fork.upper q.fork.upperCache.entries=baseHeap q s := by
  simp only [Promote.core,lowerState_eq (q:=q) canonical,List.toFinset_nil]
  rfl

include setup ext own count index in
noncomputable def Setup.entry_
    (canonical : vertexFinset (S∪T)=S∪T)
    (det : Detached d m.heap pivot.point pivot.addr) (absent : pivot.point∉S∪T)
    (arg : m.reg 2=.ptr pivot.addr) (pkt : Separate d K m.heap ps (m.reg 0)) :
    Promote.Entry d (fun _ => true) true s (lowerState q) [] root child leaf pivot ps where
  dir := q.fork.topDir
  l := q.fork.upperCache.l
  r := q.fork.upperCache.r
  A := q.fork.upperCache.a
  B := q.fork.upperCache.b
  outer := q.fork.upper
  es := q.fork.upperCache.entries
  first := (setup.header_ ext).1
  directory := (setup.header_ ext).2
  cache := by
    simp only [lowerState_eq (q:=q) canonical,List.toFinset_nil]
    exact setup.upper_ ext own
  points := by simp [lowerState_eq (q:=q) canonical,q.fork.upperHull.points]
  held := held q s
  cells := q.fork.lower
  tree := rfl
  leaf := by rw [core_eq canonical];exact setup.leaf_ ext own count
  view := by
    rw [core_eq canonical,List.toFinset_nil]
    exact setup.view ext own
  frame := by rw [core_eq canonical];exact setup.frame_ ext own count index det absent arg pkt
  links := by rw [core_eq canonical];exact setup.stacks ext own

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
