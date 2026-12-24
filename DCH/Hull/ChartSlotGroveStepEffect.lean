module

public import DCH.Hull.ChartSlotGroveStep
public import DCH.Hull.ChartSlotGroveArenaSurvey
import Mathlib.Tactic

/-! The complete upward call is allocation-only and its exact space increase is the sum of the two report and input budgets. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open PointerMachine.RecordFields Merger.Physical.BridgeCode
open JoinDelete.Physical.ForkPath.Borrowed.Compact

theorem Step.size (run : Step v w s t skipped) : t.size=s.size+volume v := by
  obtain ⟨u,_,_,_,_,_,_,_,_,_,res,last⟩ := run.records
  rw [←res.size]
  exact congrArg Finset.card (last.upper.keys.trans last.lower.keys)

theorem links_effect : Growing setLinks := by
  have handles : Growing threadHandles :=
    (script_effect true _ _).seq
      (((script_effect true _ _).loop _ _).seq (script_effect true _ _) _) _
  have first : Growing threadStart := (script_effect true _ _).seq handles _
  have second : Growing placeIncoming :=
    (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _
  exact (growing_narrow _ first).seq (growing_narrow _ second) _

theorem wake_effect : Growing wake :=
  (script_effect true park 0).seq ((links_effect.bank 6).seq (script_effect true resume 0) 0) 0

theorem patch_effect : Growing patch := by
  have pass := SingletonEdit.Patch.effect.bank 6
  exact (script_effect true _ _).seq (pass.seq
    ((script_effect true _ _).seq (pass.seq (script_effect true _ _) _) _) _) _

theorem step_growing (run : Growing Zig.Trim.arena) : Growing step := by
  have sub : Growing call := wake_effect.seq (run.bank 6) 0
  have links : Growing resolve := sub.seq ((script_effect true _ _).seq sub _) _
  exact links.seq patch_effect _

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
