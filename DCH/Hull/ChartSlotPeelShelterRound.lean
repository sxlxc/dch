module

public import DCH.Hull.ChartSlotPeelShelterJourney
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! End-to-end primary deletion and renewed forest for the next call. -/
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
variable {funds held leftCash rightCash reserve before after : ℕ}
set_option maxRecDepth 4096 in
theorem linkedRound_runs
    (tree : InstalledTree hs ranks d H out node X funds) (hx : x∈X) (pt : x.point=p)
    (trail : Trail hs ranks d p H node x (n+1) out.lines)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k J next xs time coins,linkedRound.Runs src u time (src.size+14*reports p xs) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      LinkedJourney hs ranks d p H node x out n src u J xs time coins funds := by
  have hit : p∈out.lines := upperVertices_subset _ (mem_upperChain.mp
    (tree.family.current.hull.points ▸ List.mem_map.mpr ⟨_,hx,pt⟩))
  obtain ⟨a,way,_⟩ := tree.path hx pt
  have eq := trail.path.unique way.trail.path
  obtain rfl : a=n+1 := by omega
  obtain ⟨t,i,L,b,K,e,go,ready_,held,alive,res,spine,_⟩ := linked_strike way ok closed arg slot
  obtain ⟨u,k,J,next,ys,work,bank,back,final_,kept,safe,win,nil_,same,space_,end_,post⟩ :=
    linkedUp_runs res spine tree.family hit ready_ alive
  have cap := go.output_size
  rw [e.reply] at cap space_ go
  have budget : max (src.size+8*(packet e.scene.lines p).length) u.size ≤
      src.size+14*reports p (e.scene.lines::ys) := by
    change _≤src.size+14*((packet e.scene.lines p).length+reports p ys)
    omega
  obtain ⟨Y,fuel,newTree,due⟩ := post
  refine ⟨u,k,J,next,e.scene.lines::ys,price n e.scene.lines p (7+work),bank,
    (Routine.seq_runs 0 go back).mono (by unfold price;omega) budget,final_,held.trans kept,safe,
    ⟨⟨t,L,K,e,ys,work,res,spine,end_,rfl,rfl⟩,win,nil_,?_,le_trans (le_max_right ..) budget,Y,fuel,newTree,?_⟩⟩
  · exact fun i hi => (same i hi).trans (res.saved i hi)

  simp only [reports,List.map_cons,List.sum_cons] at due ⊢
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
