module

public import DCH.Merger.Machine.ScanPivotNativeDualZone
import Mathlib.Tactic

/-! Both resident fingers may remain live while the caller alternates between sources. -/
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

namespace Zig.Dual
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open History
variable {a₀ a₁ : PositionPair} {o o' : Spot} {before after : History.State} {jobs : List Request}
  {time peak : ℕ} {e : Request}

structure Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : PositionPair) : Prop where
  enter : Arrive I d p L (a d) (b d)
  rest : Standing I d p (a (!d))
  same : b (!d)=a (!d)

theorem combined (path : Anchor.Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (pass : Motion I d p L a₀ a₁) :
    150*j+320*skipped.length+Anchor.total target_ F a₁≤Anchor.total I f a₀+620+1240*L.length := by
  have direct : 150*j+320*skipped.length+Anchor.potential target_ F d (a₁ d)≤Anchor.potential I f d (a₀ d)+470 := by
    rcases pass.enter with same|⟨b,eq,all_,go⟩
    · exact path.paid ready law legal away dis same
    · rw [eq,all_ahead ready.legal all_]
      exact path.paid ready law legal away dis go
  have parked := idle ready law legal away dis path pass.rest
  rw [total_split d,total_split (I:=I) d,pass.same]
  omega

theorem invoked (call : Anchor.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Motion before.input e.side e.point e.packet a₀ a₁) :
    Anchor.clock e before.input j skipped+Anchor.total after.input F a₁≤
      Anchor.total before.input f a₀+3221*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := combined call.receipt ready call.old.law call.eligible.edit call.eligible.away
    call.eligible.exclusive enter
  rw [call.update,Anchor.clock,Request.units,Request.next]
  omega

def Through : PositionPair → Inputs → List Request → PositionPair → Prop
  | a,_,[],b => a=b
  | a,I,e::es,b => ∃mid,Motion I e.side e.point e.packet a mid ∧ Through mid (e.next I) es b

theorem mixed (run : Anchor.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Through a₀ before.input jobs a₁) :
    time+Anchor.total after.input F a₁≤Anchor.total before.input f a₀+3221*units before.input jobs := by
  induction run generalizing a₀ with
  | nil => obtain rfl : a₀=a₁ := h;simp [units]
  | cons head _ ih =>
    obtain ⟨mid,enter,rest⟩ := h
    have fee := invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
