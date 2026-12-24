module

public import DCH.Merger.Machine.ScanPivotNativeBypassInvoke
import Mathlib.Tactic

/-! Replay the certified branches with fixed code and close the postcondition over unrestricted mixed histories. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
open History

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    History.State → Mate → List Request → History.State → Mate → ℕ → ℕ → ℕ → List Point → Prop
  | nil {s : History.State} {f : Mate} (valid : Memo.Valid D h dir l r s f) : Executes D h dir l r s f [] s f 0 s.heap.keys.card 0 []
  | cons {s u t : History.State} {e : Request} {es : List Request} {a b : Local} {i time peak a₁ a₂ : ℕ}
      {xs ys : List Point} {f M F : Mate}
      (head : Invoked D h dir l r s e u a b i f M a₁ xs)
      (tail : Executes D h dir l r u M es t F time peak a₂ ys) :
      Executes D h dir l r s f (e::es) t F (clock e s.input a₁ xs+time) (max (a.size+e.volume s.input) peak) (a₁+a₂) (xs++ys)

variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before f jobs after F time peak j skipped) :
    Memo.Valid D h dir l r after F ∧ after.input=final before.input jobs ∧
    time≤3401*units before.input jobs+150*j+350*skipped.length ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok => exact ⟨ok,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak a₁ a₂ xs ys f M F head _ ih =>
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

theorem Executes.subperm (run : Executes D h dir l r before f jobs after F time peak j skipped) :
    skipped.Subperm (Trim.siblings before.input jobs) := by
  induction run with
  | nil ok => exact .refl _
  | @cons s u t e es a b i time peak a₁ a₂ xs ys f M F head _ ih =>
    rw [head.update] at ih
    have bound := head.bound.2
    exact (List.Nodup.subperm bound.1 bound.2.1).append ih

theorem Executes.probes (run : Executes D h dir l r before f jobs after F time peak j skipped) :
    j≤2*(Trim.siblings before.input jobs).length := by
  induction run with
  | nil => exact Nat.zero_le _
  | cons head _ ih =>
    rw [head.update] at ih
    rw [Trim.siblings,List.length_append]
    have n := head.bound.1;omega

theorem Executes.limit (run : Executes D h dir l r before f jobs after F time peak j skipped) :
    time≤3401*units before.input jobs+650*(Trim.siblings before.input jobs).length := by
  have cost := run.bounds.2.2.1
  have upper := run.probes
  have lower := run.subperm.length_le
  omega

theorem sequence (start_ : Memo.Valid D h dir l r before f) (legal : Legal D h before.input jobs) :
    ∃after F time peak j skipped,Executes D h dir l r before f jobs after F time peak j skipped := by
  induction jobs generalizing before f with
  | nil => exact ⟨before,_,_,_,_,_,.nil start_⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_.ordinary _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,M,j,bad,head⟩ := invoke (s:=s) start_ legal slot rfl rfl rfl
    obtain ⟨after,_,_,_,_,_,run⟩ := ih head.valid (head.update ▸ tail)
    exact ⟨after,_,_,_,_,_,.cons head run⟩
end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
