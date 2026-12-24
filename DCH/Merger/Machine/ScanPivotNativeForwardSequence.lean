module

public import DCH.Merger.Machine.ScanPivotNativeForwardStep
import Mathlib.Tactic

/-! Chronological execution with arbitrary switching of edited side and search direction. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
open History

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → List Request → State → ℕ → ℕ → Prop
  | nil {s : State} (valid : s.Valid D h dir l r) : Executes D h dir l r s [] s 0 s.heap.keys.card
  | cons {s u t : State} {e : Request} {es : List Request} {a b : Local} {i time peak : ℕ}
      (head : Invoked D h dir l r s e u a b i)
      (tail : Executes D h dir l r u es t time peak) :
      Executes D h dir l r s (e::es) t (clock e s.input+time) (max (a.size+e.volume s.input) peak)

variable {before after : State} {jobs : List Request} {time peak : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before jobs after time peak) :
    after.Valid D h dir l r ∧ after.input=final before.input jobs ∧
    time≤1239*units before.input jobs ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok => exact ⟨ok,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak head _ ih =>
    obtain ⟨valid,eq,bound,cap,size⟩ := ih
    rw [head.update] at eq bound cap size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    have init : a.size=s.heap.keys.card := by simp [Store.size,head.input]
    refine ⟨valid,eq,?_,?_,?_⟩
    · rw [units,Request.units,clock]
      omega
    · rw [volume];omega
    · rw [volume,List.length_cons];omega

def Edits : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Allows I e.side e.point e.packet ∧ Edits (e.next I) es

theorem sequence (start_ : before.Valid D h dir l r) (legal : Legal D h before.input jobs) (permit : Edits before.input jobs) :
    ∃after time peak,Executes D h dir l r before jobs after time peak := by
  induction jobs generalizing before with
  | nil => exact ⟨before,_,_,.nil start_⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨allowed,rest⟩ := permit
    obtain ⟨i,slot⟩ := Session.slots start_ _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,head⟩ := invoke (s:=s) start_ legal slot allowed rfl rfl rfl
    obtain ⟨after,_,_,run⟩ := ih head.valid (head.update ▸ tail) (head.update ▸ rest)
    exact ⟨after,_,_,.cons head run⟩

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
