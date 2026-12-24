module

public import DCH.Hull.ChartSlotPeelShelterAccount
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A sequence of deletions with externally supplied point locators. Each return provides the next heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve : ℕ}
structure LinkedState (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (frame : Rows 6) (node : ℕ) where
  mem : Machine
  block : Block rep
  cells : List Vertex
  funds : ℕ
  H : Rows 9
  mate : ℕ → ℕ
  packed : Rows 6
  view : InstalledTree hs ranks d H block node cells funds
  ready : Descent.Ready mem H mate packed frame
  closed : Lift.Closed H
  positive : 1<block.weight

namespace LinkedState

variable {a₀ b₀ : LinkedState hs ranks d frame node}

def lines (a : LinkedState hs ranks d frame node) := a.block.lines

/-- The deletion interface receives the point handle and the current occurrence. -/
def pass (a : LinkedState hs ranks d frame node) (p : Point) (x : Vertex) :=
  (a.mem.put 0 (.ptr (d.base p))).put 2 (.ptr x.addr)

structure Call (a : LinkedState hs ranks d frame node) (p : Point)
    (b : LinkedState hs ranks d frame node) (work peak : ℕ) : Prop where
  same : b.block=((BlockState.primary hs).erase a.block p).ret
  execution : ∃x∈a.cells,x.point=p ∧ ∃n xs coins,
    Trail hs ranks d p a.H node x (n+1) a.lines ∧
    linkedPacket.Runs (a.pass p x) b.mem work peak ∧
    LinkedShipment hs ranks d p a.H node x a.block n (a.pass p x) b.mem b.H xs work coins a.funds ∧
    peak=a.mem.size+14*reports p xs+2*(packet a.lines p).length
  retains : Kept a.H a.packed a.mate b.H b.packed b.mate
  paid : work+b.funds+13144*(packet a.lines p).length+7700+400*peak ≤
    a.funds+2240*(pendingSet a.lines p).card+400*a.mem.size

theorem Call.visible (go : Call a₀ p b₀ work i) : p∈UpperChain a₀.lines := by
  obtain ⟨x,hx,pt,_⟩ := go.execution
  exact a₀.view.family.current.hull.points ▸ List.mem_map.mpr ⟨x,hx,pt⟩

theorem Call.erased (go : Call a₀ p b₀ work i) : b₀.lines=a₀.lines.erase p := by
  unfold lines
  rw [go.same]
  exact (BlockState.eraseCall hs a₀.block p).property.set_eq
    (upperVertices_subset _ (mem_upperChain.mp go.visible))

open Upward (readable External)

theorem Call.report (go : Call a₀ p b₀ work i) :
    ∃L,Extends L b₀.H ∧ External d L b₀.H (packet a₀.lines p) (b₀.mem.reg 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,res,_⟩ := go.execution
  obtain ⟨_,L,_,_,ext,pkt,_⟩ := res.stage
  exact ⟨L,ext,pkt⟩

theorem Call.locator (go : Call a₀ p b₀ work i) {q : Point} (hit : q∈a₀.lines) :
    readable d a₀.H q ∧ readable d b₀.H q := by
  obtain ⟨_,_,_,_,_,_,trail,_,res,_⟩ := go.execution
  exact res.locators trail hit

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
