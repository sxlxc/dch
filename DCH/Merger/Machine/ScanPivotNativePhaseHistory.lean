module

public import DCH.Merger.Machine.ScanPivotNativePhasePaid
import Mathlib.Tactic

/-! Composition of guard motion, isolated changes and expansions to arbitrary contiguous output runs. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}



theorem billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Starts I d p L) :
    ∃F j skipped t es loc time,Full.Receipt I d p L f F j skipped ∧
      (Full.algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+potential target_ d F≤potential I d f+3822*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    Full.runs initial law tab arg root packet legal away dis private_
  have cost := paid pass ready law ok legal away dis path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

theorem invoked (call : Full.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Starts before.input e.side e.point e.packet) :
    Full.clock e before.input j skipped+potential after.input e.side F≤
      potential before.input e.side f+3831*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := paid enter ready call.old.law call.law call.eligible.edit call.eligible.away
    call.eligible.exclusive call.receipt
  rw [call.update,Full.clock,Request.units,Request.output,Request.next]
  omega

def HistoryOn (d : Bool) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.side=d ∧ Starts I d e.point e.packet ∧ HistoryOn d (e.next I) es

theorem amortized (run : Full.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : HistoryOn d before.input jobs) :
    time+potential after.input d F≤potential before.input d f+3831*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨rfl,enter,rest⟩ := h
    have fee := invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega




end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
