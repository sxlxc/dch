module

public import DCH.Hull.ChartSlotPeelShelterSlot
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! The singleton has no caches and no outstanding visibility or initialization credit. -/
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

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}

namespace FreshSlot
open Descent (Fragment)
set_option maxRecDepth 4096 in
theorem single_runs (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (x : src.reg 0=.scalar p.1) (y : src.reg 1=.scalar p.2) :
    ∃u k J next node base slot,single.Runs src u 325 (src.size+6) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ base∉H.keys ∧
      InstalledTree hs ranks (withLeaf d p node base slot) J
        ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] 0 ∧
      u.reg 22=.ptr node ∧ u.reg 3=.ptr base ∧ u.reg 4=.ptr slot ∧
      u.reg 36=src.reg 36 ∧ u.reg 27=src.reg 27 ∧ u.reg 28=src.reg 28 := by
  have ev : clearPorts.exec src=some (prepared src) := rfl
  have clear_ := (clearPorts.sound 0 ev).1
  obtain ⟨u,k,J,next,node,base,slot,go,post,keep,more,fresh,tree,top,addr,occ,_⟩ :=
    Mint.packed hs d (p:=p) x y old (start ok closed x y)
  let file := Store.extra (R:=26) (K:=11) (prepared src)
  let v := u.extend file
  have bank := (Lift.compile Mint.program).bank_runs file go
  unfold local_ file at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 clear_ bank
  have time : clearPorts.cost=44 := by decide
  have bound : (Store.base (R:=26) (K:=11) (prepared src)).size=src.size := rfl
  have empty : InstalledTree hs ranks (withLeaf d p node base slot) J
      ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] 0 :=
    InstalledTree.tiny tree.family ((BlockState.primary hs).leaf_weight p).le
  refine ⟨v,k,J,next,node,base,slot,full.mono (by omega) (by omega),
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,keep,
      post.ready.1,more,fresh,empty,top,addr,occ,rfl,rfl,rfl⟩

end FreshSlot

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
