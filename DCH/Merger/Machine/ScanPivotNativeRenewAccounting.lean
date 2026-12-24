module

public import DCH.Merger.Machine.ScanPivotNativeRenewVolume
import Mathlib.Tactic

/-! Mixed-source accounting with the state potential, including automatic payment from the input-only geometric criterion. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Renew
open March Memo Trim Glide Region Anchor Relay
open Shield (marks Test Trace)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace} {e : Request}

def Through : Inputs → List Request → Trace → Prop
  | _,[],[] => True
  | I,e::es,(f,w)::log_ => Pass I e.side e.point e.packet f w ∧ Through (e.next I) es log_
  | _,_,_ => False

def Controlled : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Calm I e.side e.point e.packet ∧ Controlled (e.next I) es

theorem Invoked.paid (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped)
    (pass : Pass before.input e.side e.point e.packet f wallet) :
    clock e before.input k j skipped+stock after.input F new_≤
      stock before.input f wallet+9428*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := combined call.receipt ready call.old.law call.ready call.eligible.edit
    call.eligible.away call.eligible.exclusive pass
  rw [call.update,clock,Request.units,Request.next]
  omega

theorem mixed (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (pass : Through before.input jobs log_) :
    time+stock after.input F new_≤stock before.input f wallet+9428*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨step,rest⟩ := pass
    have fee := head.paid step
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

theorem admissible (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Controlled before.input jobs) : Through before.input jobs log_ := by
  induction run with
  | nil => trivial
  | cons head _ ih =>
    obtain ⟨step,rest⟩ := path
    have off := was_exclusive head.eligible.away head.eligible.exclusive
    exact ⟨step.pass off head.ready,head.update ▸ ih (head.update ▸ rest)⟩

theorem paid (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Controlled before.input jobs) :
    time+stock after.input F new_≤stock before.input f wallet+9428*units before.input jobs :=
  mixed run (admissible run path)

end Zig.Renew

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
