module

public import DCH.Merger.Machine.ScanPivotNativeChoose
import Mathlib.Tactic

/-! Run on the same directory created by fork. Register zero names the published parent shell and register one the borrowed replacement packet. No registers from creation are reserved. -/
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

namespace Init

theorem Primed.run (c : Primed h s.heap D I dir xs)
    (slot : s.reg 0=.ptr x.addr) (hx : x∈xs) (point : x.point=p)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : ∀q∈L,D.base q∈h.keys) (all_ : p∉L → fresh_=L) :
    ∃t loc,(dispatch choose).Runs s t (209+37*L.length+51*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Answer c t d p L loc := by
  have entry := c.locators _ hx
  rw [point] at entry
  obtain ⟨t,loc,go,out⟩ := dispatch_runs (code:=choose) (cost:=200+37*L.length+51*(fresh_).length)
    c.current c.known rfl slot entry rfl packet legal away
    (fun _ initial arg root pkt => choose_runs initial arg root pkt legal away dis (c.durable live) all_)
  exact ⟨t,loc,go.mono (by omega) le_rfl,c.answer out⟩

theorem Primed.upper (c : Primed h s.heap D I dir xs)
    (slot : s.reg 0=.ptr x.addr) (hx : x∈xs) (point : x.point=p)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (other : I.side (!d)=[]) (live : ∀q∈L,D.base q∈h.keys) :
    ∃t loc,(dispatch choose).Runs s t (209+37*L.length+51*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Answer c t d p L loc := by
  have entry := c.locators _ hx
  rw [point] at entry
  obtain ⟨t,loc,go,out⟩ := dispatch_runs (code:=choose) (cost:=200+37*L.length+51*(fresh_).length)
    c.current c.known rfl slot entry rfl packet legal (by simp [other])
    (fun _ initial arg root pkt => emptySide initial arg root pkt legal other (c.durable live))
  exact ⟨t,loc,go.mono (by omega) le_rfl,c.answer out⟩

theorem Primed.silent (c : Primed h s.heap D I dir xs)
    (slot : s.reg 0=.ptr x.addr) (hx : x∈xs) (point : x.point=p)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : ∀q∈L,D.base q∈h.keys) (empty : fresh_=[]) :
    ∃t loc,(dispatch (replace Mark.guardPair)).Runs s t (164+37*L.length)
      (s.size+2*L.length) ∧ Answer c t d p L loc := by
  have entry := c.locators _ hx
  rw [point] at entry
  obtain ⟨t,loc,go,out⟩ := dispatch_runs (code:=replace Mark.guardPair) (cost:=140+Mark.guardCost+37*L.length)
    c.current c.known rfl slot entry rfl packet legal away
    (fun _ initial arg root pkt => by
      rw [empty,List.length_nil,Nat.add_zero]
      exact Mark.silent initial arg root pkt legal gone away dis (c.durable live) empty)
  rw [empty,List.length_nil,Nat.add_zero,show Mark.guardCost=15 by decide] at go
  exact ⟨t,loc,go.mono (by omega) le_rfl,c.answer out⟩

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
