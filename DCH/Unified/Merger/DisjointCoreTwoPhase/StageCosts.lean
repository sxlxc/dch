module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Settled
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FuseAll
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReturnPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Fusion Phase

namespace Engine

def effort (xs : List SiteData) (js : List Job) (a b : Phase.Queue) (m raw : ℕ) :=
  rate * (5*xs.length + 5*js.length) + C_slice * (a.tested+b.tested) +
    pickPrice * (a.picked+b.picked) + charges js + 110*js.length + Cleanup.cost m raw + 34

theorem reverse_reserve (ys : List SiteData) : archiveReserve ys.reverse = archiveReserve ys := by
  simp [archiveReserve]

theorem telescope {s u v w : State} {xs ys zs : List SiteData} {a b : Phase.Queue}
    {js : List Job} {r p t q i j k : ℕ} (m raw : ℕ)
    (first : PhaseResult s u xs a r p i) (budget : credit js ≤ archiveReserve a.done)
    (cost : j + archiveReserve zs + archiveReserve ys ≤ credit js + charges js + 9)
    (len : ys.length = js.length) (last : PhaseResult (candidates side v) w ys.reverse b t q k) :
    i+1+(110*js.length+3+1+j+1+(k+16+1+Cleanup.cost m raw)) + archiveReserve zs.reverse +
      archiveReserve b.done + extra_core * (a.picked+b.picked) ≤
      archiveReserve xs + effort xs js a b m raw := by
  have h := last.bill
  rw [reverse_reserve,List.length_reverse,len] at h
  have := first.bill
  rw [reverse_reserve,effort,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

def volume (js : List Job) := (js.map fun j => 1+j.mid.length+j.vs.length).sum
def fusionPrice := joinRate + treeRate + 139

theorem fusion_bounds (js : List Job) :
    charges js ≤ fusionPrice * volume js ∧ space js ≤ 46 * volume js := by
  induction js with
  | nil => simp [charges,volume,space]
  | cons j js ih =>
    change j.charge + 2 + charges js ≤ fusionPrice * (1+j.mid.length+j.vs.length+volume js) ∧
      j.room + space js ≤ 46 * (1+j.mid.length+j.vs.length+volume js)
    have mid := Nat.mul_le_mul_right j.mid.length (show joinRate ≤ fusionPrice by
      unfold fusionPrice;omega)
    have vs := Nat.mul_le_mul_right j.vs.length (show treeRate+17 ≤ fusionPrice by
      unfold fusionPrice;omega)
    simp only [Job.charge,Job.room,Nat.mul_add,Nat.mul_one]
    have price : fusionPrice = joinRate + treeRate + 139 := rfl
    omega

def units (xs : List SiteData) (js : List Job) (a b : Phase.Queue) (m raw : ℕ) :=
  1 + xs.length + js.length + volume js + a.tested + b.tested + a.picked + b.picked + m + raw

end Engine

def C_tp := 5*rate + 110 + C_slice + pickPrice + Engine.fusionPrice + Cleanup.retired.rate + 65
def C_tp_space := 46

namespace Engine

theorem estimate (xs : List SiteData) (js : List Job) (a b : Phase.Queue) (m raw : ℕ) :
    effort xs js a b m raw ≤ C_tp * units xs js a b m raw := by
  have pay := (fusion_bounds js).1
  have part (x d : ℕ) (le : x ≤ C_tp) := Nat.mul_le_mul_right d le
  have one := part (5*rate) xs.length (by unfold C_tp;omega)
  have pack := part (5*rate + 110) js.length (by unfold C_tp;omega)
  rw [Nat.add_mul,Nat.mul_comm 5 rate,Nat.mul_assoc] at pack
  have two := part C_slice (a.tested+b.tested) (by unfold C_tp;omega)
  have three := part pickPrice (a.picked+b.picked) (by unfold C_tp;omega)
  have four := part fusionPrice (volume js) (by unfold C_tp;omega)
  have six := part Cleanup.retired.rate m (by unfold C_tp;omega)
  have seven := part 16 raw (by unfold C_tp;omega)
  have bound : Cleanup.retired.rate + 65 ≤ C_tp := by unfold C_tp;omega
  rw [Nat.mul_comm 5 rate,Nat.mul_assoc] at one
  simp only [effort,units,Cleanup.cost,Cleanup.reclaimCost,Cleanup.clock,Nat.mul_add,Nat.mul_one] at one two three ⊢
  omega

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
