module

public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerResult
public import DCH.Hull.ChartSlotGroveTableSurvivors
import Mathlib.Tactic

/-! An arbitrary joined block runs its full packed descent and return. It produces an ordered external report, retains surviving addresses, and restores the same represented root for further calls. -/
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

open Upward (reports prepaid roundPacket Shipment External)
open JoinDelete.ReplyPath (remaining)
open Merger.Physical (Cell)

theorem nested_runs (tree : Family hs ranks ∅ d H out node X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    let fresh := ((BlockState.primary hs).erase out p).ret
    let report := JoinDelete.newlyVisible out.lines fresh.lines
    ∃n dst k J next xs time Y,roundPacket.Runs src dst time
      (src.size+14*reports p xs+2*report.length) ∧
      Descent.Ready dst J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Shipment hs ranks d p H node x out.lines n src dst J xs time ∧
      Family hs ranks ∅ d J fresh node Y ∧ 1<fresh.weight ∧
      (∀y∈X,y.point≠p → y∈Y) ∧
      (∃L,Extends L J ∧ External d L J report (dst.reg 2)) ∧
      xs.length=n+1 ∧ xs.length<out.weight ∧ 2^xs.length=out.weight ∧
      time+7000*remaining p xs+13944*report.length ≤ prepaid out.lines xs+296 := by
  obtain ⟨n,go,h⟩ := weighed tree hx pt
  cases n with
  | zero =>
    cases go with
    | stop _ _ weight => omega
  | succ n =>
    obtain ⟨u,k,J,next,xs,time,run,ready,held,close,result,post⟩ :=
      Upward.packet_tree tree hx pt go.trail ok closed arg slot
    obtain ⟨Y,fresh⟩ := post (terminalClosure hs ranks d p)
    have hit : p∈out.lines := upperVertices_subset _ (mem_upperChain.mp
      (tree.current.hull.points ▸ List.mem_map.mpr ⟨_,hx,pt⟩))
    have weight : ((BlockState.primary hs).erase out p).ret.weight=out.weight :=
      (BlockState.eraseCall hs out p).property.weight
    obtain ⟨count,_,bound⟩ := result.bound
    dsimp only
    rw [show ((BlockState.primary hs).erase out p).ret.lines=out.lines.erase p from
      (BlockState.primary hs).erase_set _ _ hit]
    exact ⟨n,u,k,J,next,xs,time,Y,run,ready,held,close,result,fresh,weight.symm ▸ joined,
      result.retain X tree.current.thread Y fresh.current.thread,result.report,count,
      count.symm ▸ h,by rw [count,go.weight],bound⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
