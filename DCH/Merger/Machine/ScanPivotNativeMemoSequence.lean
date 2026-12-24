module

public import DCH.Merger.Machine.ScanPivotNativeMemoInvoke
import Mathlib.Tactic

/-! Mixed histories with retained cache and a subpermutation bound. The reserve telescopes over any screened stretch at a fixed right guard. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

open History
variable {f F : Mate}

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → Mate → List Request → State → Mate → ℕ → ℕ → List Point → Prop
  | nil {s : State} {f : Mate} (valid : Valid D h dir l r s f) : Executes D h dir l r s f [] s f 0 s.heap.keys.card []
  | cons {s u t : State} {e : Request} {es : List Request} {a b : Local} {i time peak : ℕ}
      {xs ys : List Point} {f M F : Mate}
      (head : Invoked D h dir l r s e u a b i f M xs)
      (tail : Executes D h dir l r u M es t F time peak ys) :
      Executes D h dir l r s f (e::es) t F (clock e s.input xs+time) (max (a.size+e.volume s.input) peak) (xs++ys)

variable {before after : State} {jobs : List Request} {time peak : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before f jobs after F time peak skipped) :
    Valid D h dir l r after F ∧ after.input=final before.input jobs ∧
    time≤1726*units before.input jobs+320*skipped.length ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok => exact ⟨ok,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak xs ys f M F head _ ih =>
    obtain ⟨valid,eq,bound,cap,size⟩ := ih
    rw [head.update] at eq bound cap size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    have init : a.size=s.heap.keys.card := by simp [Store.size,head.input]
    refine ⟨valid,eq,?_,?_,?_⟩
    · rw [units,Request.units,clock,List.length_append]
      omega
    · rw [volume];omega
    · rw [volume,List.length_cons];omega

theorem Executes.subperm (run : Executes D h dir l r before f jobs after F time peak skipped) :
    skipped.Subperm (Trim.siblings before.input jobs) := by
  induction run with
  | nil ok => exact .refl _
  | @cons s u t e es a b i time peak xs ys f M F head _ ih =>
    rw [head.update] at ih
    have bound := head.receipt.bound
    exact (List.Nodup.subperm bound.1 bound.2.1).append ih

theorem Executes.limit (run : Executes D h dir l r before f jobs after F time peak skipped) :
    time≤1726*units before.input jobs+320*(Trim.siblings before.input jobs).length :=
  run.bounds.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 320 run.subperm.length_le) _)

theorem sequence (start_ : Valid D h dir l r before f) (legal : Legal D h before.input jobs) :
    ∃after F time peak skipped,Executes D h dir l r before f jobs after F time peak skipped := by
  induction jobs generalizing before f with
  | nil => exact ⟨before,_,_,_,_,.nil start_⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_.ordinary _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,M,bad,head⟩ := invoke (s:=s) start_ legal slot rfl rfl rfl
    obtain ⟨after,_,_,_,_,run⟩ := ih head.valid (head.update ▸ tail)
    exact ⟨after,_,_,_,_,.cons head run⟩


def Stretch (d : Bool) (y : Point) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.side=d ∧ Screened I d e.point y ∧ Stretch d y (e.next I) es

theorem Executes.amortized (run : Executes D h dir l r before f jobs after F time peak skipped)
    (h : Stretch d y before.input jobs) :
    time+reserve after.input F d y≤reserve before.input f d y+1726*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨rfl,screen,tail⟩ := h
    have fee := head.paid screen
    rw [←head.update] at tail
    have later := ih tail
    rw [units,←head.update]
    omega

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
