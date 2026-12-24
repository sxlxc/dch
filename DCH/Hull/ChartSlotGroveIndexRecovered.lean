module

public import DCH.Hull.ChartSlotGroveIndexRestore
import Mathlib.Tactic

/-! Derive the physical journey, all charges and the reusable root from a represented indexed family. -/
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

open Upward (reports price)
theorem recovery (guard_ : Protection hs ranks d p Sound)
    (tree : Family hs ranks ∅ d H out node X) (hx : x∈X) (pt : x.point=p)
    (trail : Trail hs ranks d p H node x (n+1) out.lines)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k J next xs time,roundTrip.Runs src u time (src.size+14*reports p xs) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Journey hs ranks d p H node x out.lines n src u J xs time ∧
      (TerminalClosure hs ranks d p → ∃Y,Family hs ranks ∅ d J ((BlockState.primary hs).erase out p).ret node Y) := by
  obtain ⟨t,a,L,b,K,e,go,ready_,held,alive,res,spine,_⟩ := measured_strike (weigh tree hx pt trail) ok closed arg slot
  obtain ⟨u,k,J,next,ys,work,back,final_,kept,safe,win,nil_,same,space_,end_⟩ :=
    upCode_runs res tree.layout ready_ alive
  have cap := go.output_size
  rw [e.reply] at cap space_ go
  have budget : max (src.size+8*(packet e.scene.lines p).length) u.size ≤
      src.size+14*reports p (e.scene.lines::ys) := by
    change _≤src.size+14*((packet e.scene.lines p).length+reports p ys)
    omega
  have hit : p∈out.lines := upperVertices_subset _ (mem_upperChain.mp
    (tree.current.hull.points ▸ List.mem_map.mpr ⟨_,hx,pt⟩))
  refine ⟨u,k,J,next,e.scene.lines::ys,price n e.scene.lines p work,
    (Routine.seq_runs 0 go back).mono (by unfold price;omega) budget,final_,held.trans kept,safe,
    ⟨⟨t,L,K,e,ys,work,res,end_,rfl,rfl⟩,win,nil_,?_,le_trans (le_max_right ..) budget⟩,
    fun base => Exit.restored guard_ base res spine end_ tree hit⟩
  exact fun i hi => (same i hi).trans (res.saved i hi)

theorem recovered_runs (guard_ : Protection hs ranks d p Sound) (base : TerminalClosure hs ranks d p)
    (tree : Family hs ranks ∅ d H out node X) (hx : x∈X) (pt : x.point=p)
    (trail : Trail hs ranks d p H node x (n+1) out.lines)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k J next xs time,roundTrip.Runs src u time (src.size+14*reports p xs) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Journey hs ranks d p H node x out.lines n src u J xs time ∧
      ∃Y,Family hs ranks ∅ d J ((BlockState.primary hs).erase out p).ret node Y := by
  obtain ⟨u,k,J,next,xs,time,go,ready,kept,alive,path,finish⟩ :=
    recovery guard_ tree hx pt trail ok closed arg slot
  exact ⟨u,k,J,next,xs,time,go,ready,kept,alive,path,finish base⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
