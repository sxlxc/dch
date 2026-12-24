module

public import DCH.Hull.ChartSlotPeelShelterForecast
import Mathlib.Tactic

/-! Preserve the original merger and cursor contract while bypassing unnecessary searches. -/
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

def forecastBranch : Routine 16 9 :=
  .seq 0 (forecast.code 0) (.branch sameTotal (fastClimb true) (fastClimb false))

theorem forecastBranch_runs (hot : Online v.pair) (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) (old : Old v) (known : CountPair v s.heap) :
    ∃skip c,forecastBranch.Runs s c (fastCharge v (liable v skip)+20) c.size ∧
      Went v w s c skip ∧ Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7 := by
  let a := counted s v.child v.leftNode v.rightNode
    (UpperChain left_).length (UpperChain right_).length (UpperChain v.lines).length
  let shortcut := decide (NoChange v)
  obtain ⟨read,test⟩ := forecast_runs pending curr known
  have moved : Window d p v.chosen.lines v.nodeOf a := by
    obtain ⟨pre,xs,post,cn,hu,pts,pr,enm⟩ := win.stored
    exact ⟨win.header,pre,xs,post,cn,hu,pts,pr,enm⟩
  have safe : shortcut=true → packet v.lines p=[] := fun h => no_change (of_decide_eq_true h)
  obtain ⟨skip,c,run,ret⟩ := fastClimb_runs (s:=a) safe hot pending curr moved
    (active _ v.selected_tree.current.thread) old
  have keeps := fast_scratch (s:=a) safe hot pending curr moved active old run
  have eq : (if shortcut then fastClimb true else fastClimb false)=fastClimb shortcut := by
    cases shortcut <;> rfl
  have bill : Compact.Zig.Trim.chargedList shortcut skip=liable v skip := by
    simp [Compact.Zig.Trim.chargedList,shortcut,liable]
  rw [←eq,bill] at run
  have choose := Routine.branch_runs (P:=fastClimb true) (Q:=fastClimb false) test run
  have issued := Routine.seq_runs 0 read choose
  have room : s.size≤c.size := run.input_size
  refine ⟨skip,c,issued.mono (by omega) ?_,
    ⟨ret.receipt,ret.window,ret.parent,ret.survivors,ret.size,ret.caches,ret.record⟩,keeps⟩
  exact max_le room (max_le room le_rfl)

open PointerMachine.RecordFields

theorem forecast_growing : Growing forecastBranch :=
  (script_effect true _ _).seq ((fastClimb_growing true).branch (fastClimb_growing false) _) _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
