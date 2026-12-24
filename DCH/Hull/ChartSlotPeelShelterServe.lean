module

public import DCH.Hull.ChartSlotPeelShelterCall
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! The visible-deletion call can be repeated with the returned physical state. -/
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

namespace LinkedState

variable {a₀ b₀ : LinkedState hs ranks d frame node}
theorem serve (a : LinkedState hs ranks d frame node) (hx : x∈a.cells) (pt : x.point=p) :
    ∃b work peak, Call a p b work peak ∧ linkedPacket.Runs (a.pass p x) b.mem work peak := by
  obtain ⟨n,go,_⟩ := a.view.path hx pt
  cases n with
  | zero =>
    have one : a.block.weight=1 := by simpa using go.weighed.weight
    exact False.elim ((Nat.lt_irrefl 1) (one ▸ a.positive))
  | succ n =>
    have ready : Descent.Ready (a.pass p x) a.H a.mate a.packed frame :=
      ⟨a.ready.heap,a.ready.dis,a.ready.packed_,a.ready.release⟩
    obtain ⟨u,k,J,next,ys,time,bank,run,ok,kept,safe,res⟩ :=
      linkedPacket_runs a.view hx pt go.trail ready a.closed rfl rfl
    obtain ⟨Y,fuel,post,skip,nd,mem,due⟩ := res.charged
    have same : ((BlockState.primary hs).erase a.block p).ret.weight=a.block.weight :=
      (BlockState.eraseCall hs a.block p).property.weight
    let b : LinkedState hs ranks d frame node :=
      ⟨u,_,Y,fuel,J,next,k,post,ok,safe,by rw [same];exact a.positive⟩
    have lim : skip.length≤(pendingSet a.lines p).card := by
      rw [←List.toFinset_card_of_nodup nd]
      exact Finset.card_le_card (fun _ hit => mem _ (List.mem_toFinset.mp hit))
    refine ⟨b,_,_,⟨rfl,⟨x,hx,pt,n,ys,bank,go.trail,run,res,rfl⟩,kept,?_⟩,run⟩
    change time+fuel+13144*(packet a.block.lines p).length+7700+
        400*(a.mem.size+14*reports p ys+2*(packet a.block.lines p).length) ≤
        a.funds+2240*(pendingSet a.lines p).card+400*a.mem.size
    omega

theorem call (a : LinkedState hs ranks d frame node) (visible : p∈UpperChain a.lines) :
    ∃b work peak, Call a p b work peak := by
  rw [lines,←a.view.family.current.hull.points] at visible
  obtain ⟨x,hx,pt⟩ := List.mem_map.mp visible
  obtain ⟨b,work,peak,go,_⟩ := a.serve hx pt
  exact ⟨b,work,peak,go⟩

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
