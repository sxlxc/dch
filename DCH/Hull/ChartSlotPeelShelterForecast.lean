module

public import DCH.Hull.ChartSlotPeelShelterCount
import Mathlib.Tactic

/-! Read both exposed child lengths and compare their sum to the old hull count. -/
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

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

def CountWord (J : Rows 9) (i : ℕ) (S : Finset Point) :=
  Wire.word J i 2=some (.scalar (UpperChain S).length)

def CountPair (v : Layer hs ranks d p H) (J : Rows 9) :=
  CountWord J v.leftNode (v.leftBlock.lines.erase p) ∧
  CountWord J v.rightNode (v.rightBlock.lines.erase p)

def forecast : Script 16 9 :=
  ops [.read 8 2 10,.read 10 3 11,.read 11 2 11,.read 10 4 12,.read 12 2 12,.read 10 2 10,
    .assignment (.arithmetic .add 11 12 11),.assignment (.constant 1 13),
    .assignment (.arithmetic .add 11 13 11)]

def sameTotal : Comparison 16 := .equal 10 11

def counted (s : Store 16 9) (mid i j l r n : ℕ) :=
  ((((((((s.put 10 (.ptr mid)).put 11 (.ptr i)).put 11 (.scalar l)).put 12
    (.ptr j)).put 12 (.scalar r)).put 10 (.scalar n)).put 11 (.scalar (l+(r : ℝ)))).put 13
    (.scalar 1)).put 11 (.scalar (l+(r : ℝ)+1))

theorem forecast_runs
    (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (known : CountPair v s.heap) :
    let a := counted s v.child v.leftNode v.rightNode
      (UpperChain left_).length (UpperChain right_).length (UpperChain v.lines).length
    (forecast.code 0).Runs s a 18 s.size ∧ sameTotal.target a=some (decide (NoChange v)) := by
  obtain ⟨r,rd,addr⟩ := Option.map_eq_some_iff.mp pending.forward.header
  obtain ⟨l,lr,ln⟩ := Option.map_eq_some_iff.mp known.1
  obtain ⟨q,qr,qn⟩ := Option.map_eq_some_iff.mp known.2
  obtain ⟨head,hr,ll,rr,hi⟩ : ∃row,s.heap.lookup v.child=some row ∧ row 3=.ptr v.leftNode ∧
      row 4=.ptr v.rightNode ∧ row 2=.scalar (UpperChain v.lines).length := by
    have count : v.pair.fork.lower.length=(UpperChain v.lines).length := by
      simpa only [List.length_map,Layer.lines] using congrArg List.length v.pair.fork.lowerHull.points
    rw [←count]
    exact ⟨_,pending.lowerLevel.data,rfl,rfl,rfl⟩
  have act : forecast.exec s=some (counted s v.child v.leftNode v.rightNode
      (UpperChain left_).length (UpperChain right_).length (UpperChain v.lines).length) := by
    simp [forecast,counted,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,Arithmetic.eval,
      curr,rd,addr,hr,ll,rr,hi,lr,ln,qr,qn]
  refine ⟨(forecast.sound 0 act).1,?_⟩
  have eq : ((UpperChain v.lines).length:ℝ) =
      (UpperChain left_).length+((UpperChain right_).length:ℝ)+1 ↔ NoChange v := by
    unfold NoChange
    rw [eq_comm]
    norm_cast
  simp [counted,sameTotal,Comparison.target,Store.put,Function.update,eq]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
