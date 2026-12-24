module

public import DCH.Merger.Machine.ScanPivotNativeGlideClear
import Mathlib.Tactic

/-! The moving certificate and the retired opposite prefix together pay for the two traversals, including unscreened bridge reports. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

theorem Invoked.billed (call : Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Eligible before.input e.side e.point e.packet y) (pos : x=e.point ∨ x=y) :
    clock e before.input j skipped+potential after.input F e.side y≤
      potential before.input f e.side x+2397*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := call.receipt.complete ready call.old.law call.eligible.edit call.eligible.away
    call.eligible.exclusive enter pos
  rw [call.update,clock,Request.units,Request.next]
  omega

def Procession (d : Bool) : Point → Inputs → List Request → Point → Prop
  | x,_,[],y => x=y
  | x,I,e::es,y => ∃z,e.side=d ∧ Eligible I d e.point e.packet z ∧ (x=e.point ∨ x=z) ∧
      Procession d z (e.next I) es y

theorem Executes.billed (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Procession d x before.input jobs y) :
    time+potential after.input F d y≤potential before.input f d x+2397*units before.input jobs := by
  induction run generalizing x with
  | nil => obtain rfl : x=y := h;simp [units]
  | cons head _ ih =>
    obtain ⟨z,rfl,enter,pos,rest⟩ := h
    have fee := head.billed enter pos
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

def Deletions (d : Bool) : Point → Inputs → List Request → Point → Prop
  | x,_,[],y => x=y
  | x,I,e::es,y => ∃z,e.side=d ∧ e.packet=[] ∧ Clear I d e.point z ∧ (x=e.point ∨ x=z) ∧
      Deletions d z (e.next I) es y

theorem Executes.clear (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Deletions d x before.input jobs y) : Procession d x before.input jobs y := by
  induction run generalizing x with
  | nil => exact h
  | cons head _ ih =>
    obtain ⟨z,rfl,empty,homogeneous,pos,rest⟩ := h
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    have edit := head.eligible.edit
    rw [empty] at edit
    rw [←head.update] at rest
    refine ⟨z,rfl,Or.inr ?_,pos,?_⟩
    · rw [empty];exact homogeneous.tail ready.legal edit
    · rw [←head.update];exact ih rest

theorem Executes.deletions (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Deletions d x before.input jobs y) :
    time+potential after.input F d y≤potential before.input f d x+2397*units before.input jobs :=
  run.billed (run.clear h)

theorem billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (h : Eligible I d p L y) (pos : x=p ∨ x=y) :
    ∃F j skipped t es loc time,Receipt I d p L f F j skipped ∧
      (algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+potential target_ F d y≤potential I f d x+2388*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    runs initial law tab arg root packet legal away dis private_
  have cost := path.complete ready law legal away dis h pos
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
