module

public import DCH.Hull.ChartSlotPeelShelterBoth
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Starting with no prior caches, construct the first genuine pair and spend its credit on actual calls. -/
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
variable {q : Point} {ps : List Point}

def build : Descent.Program := .seq 0 both Mint.pair

def two (hs : Merger.Spec op rep φ C) (p q : Point) :=
  let m := BlockState.primary hs
  m.join (m.singleton p).ret (m.singleton q).ret

theorem ready_pair (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (x : src.reg 0=.scalar p.1) (y : src.reg 1=.scalar p.2)
    (x' : src.reg 27=.scalar q.1) (y' : src.reg 28=.scalar q.2) (ne : p≠q) :
    let z := two hs p q
    ∃e node,∃a : LinkedState hs ranks e frame node,
      build.Runs src a.mem (938*z.time+734) (src.size+12+6*z.time) ∧
      a.mem.reg 4=.ptr node ∧ a.block=z.ret ∧ a.lines={p,q} ∧
      Kept H m mate a.H a.packed a.mate ∧ Extends H a.H ∧
      134*z.time+a.funds≤1506*z.time+112000 := by
  let M := BlockState.primary hs
  obtain ⟨u,o,R,f,e,i,j,A,B,go,issued,held,closed_,ext,_,one,other,ra,rb⟩ :=
    both_runs hs d ok closed old x y x' y' ne
  have pl : (M.singleton p).ret.lines={p} := M.leaf_set p
  have ql : (M.singleton q).ret.lines={q} := M.leaf_set q
  have pw : (M.singleton p).ret.weight=1 := M.leaf_weight p
  have qw : (M.singleton q).ret.weight=1 := M.leaf_weight q
  have apart : Disjoint (M.singleton p).ret.lines (M.singleton q).ret.lines := by
    rw [pl,ql];simp [ne]
  obtain ⟨v,k,J,next,node,Y,fuel,join_,safe,keep,alive,more,_,tree,root,_,bill⟩ :=
    linked_pair_runs one other (present_leaf hs p) (present_leaf hs q) apart
      (pw.trans qw.symm) issued closed_ ra rb
  have size : (two hs p q).ret.weight=2 :=
    (M.join_weight _ _).trans (by change (M.singleton p).ret.weight+(M.singleton q).ret.weight=2
                                  rw [pw,qw])
  let a : LinkedState hs ranks e frame node :=
    ⟨v,(two hs p q).ret,Y,fuel,J,next,k,tree,safe,alive,by rw [size];decide⟩
  have height := go.output_size
  let z := two hs p q
  change 134*z.time+fuel≤0+0+1506*z.time+56000*((M.singleton p).ret.weight+(M.singleton q).ret.weight) at bill
  rw [pw,qw] at bill
  change Mint.pair.Runs u v (938*(two hs p q).time+70) (u.size+6*(two hs p q).time) at join_
  rw [Nat.zero_add] at bill
  refine ⟨e,node,a,(Routine.seq_runs 0 go join_).mono (by omega) (by omega),root,rfl,?_,
    held.trans keep,ext.trans more,bill⟩
  have eq : a.lines=(M.singleton p).ret.lines∪(M.singleton q).ret.lines := M.join_set _ _ apart
  rw [eq,pl,ql]
  simp

end FreshSlot

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
