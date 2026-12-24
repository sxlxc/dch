module

public import DCH.Merger.Machine.ScanPivotNativeReboundStep
import Mathlib.Tactic

/-! Only actual probe charges are exposed in the combined ledger. The old survey remains a correctness witness independent of the selected direction. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History

def charged (I : Inputs) (e : Request) (xs : List Point) :=
  if Special I e.side e.point e.packet then [] else xs

theorem charged_length (I : Inputs) (e : Request) (xs : List Point) :
    (charged I e xs).length=charge (Special I e.side e.point e.packet) xs := by
  unfold charged charge
  split <;> rfl

theorem charged_le (I : Inputs) (e : Request) (xs : List Point) :
    (charged I e xs).Subperm xs := by
  unfold charged
  split
  · exact List.Nodup.subperm (by simp) (by simp)
  · exact .refl _


inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    History.State → Mate → Wallet → List Request → History.State → Mate → Wallet → ℕ → ℕ → ℕ → ℕ → List Point → Prop
  | nil {s : History.State} {f : Mate} {wallet : Wallet} (valid : Memo.Valid D h dir l r s f) (charged : Relay.Valid s.input wallet) :
      Executes D h dir l r s f wallet [] s f wallet 0 s.heap.keys.card 0 0 []
  | cons {s u t : History.State} {e : Request} {es : List Request} {a b : Local} {i time peak b₁ b₂ a₁ a₂ : ℕ}
      {xs ys : List Point} {f M F : Mate} {c w z : Wallet}
      (head : Invoked D h dir l r s e u a b i f c M w b₁ a₁ xs)
      (tail : Executes D h dir l r u M w es t F z time peak b₂ a₂ ys) :
      Executes D h dir l r s f c (e::es) t F z (clock e s.input b₁ a₁ xs+time) (max (a.size+e.volume s.input) peak) (b₁+b₂) (a₁+a₂) (charged s.input e xs++ys)

variable {before after : History.State} {jobs : List Request} {time peak k : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    Memo.Valid D h dir l r after F ∧ Relay.Valid after.input new_ ∧ after.input=final before.input jobs ∧
    time≤5665*units before.input jobs+180*k+150*j+500*skipped.length ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok charge => exact ⟨ok,charge,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ xs ys f M F c w z head _ ih =>
    obtain ⟨valid,charge,eq,bound,cap,size⟩ := ih
    rw [head.update] at eq bound cap size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    have init : a.size=s.heap.keys.card := by simp [Store.size,head.input]
    refine ⟨valid,charge,eq,?_,?_,?_⟩
    · rw [units,Request.units,clock,List.length_append,charged_length]
      omega
    · rw [volume];omega
    · rw [volume,List.length_cons];omega

theorem Executes.subperm (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    skipped.Subperm (Trim.siblings before.input jobs) := by
  induction run with
  | nil ok => exact .refl _
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ xs ys f M F c w z head _ ih =>
    rw [head.update] at ih
    have bound := head.bound.2.2
    exact ((charged_le s.input e xs).trans (List.Nodup.subperm bound.1 bound.2.1)).append ih

theorem Executes.probes (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    k≤(Trim.siblings before.input jobs).length ∧ j≤2*(Trim.siblings before.input jobs).length := by
  induction run with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons head _ ih =>
    rw [head.update] at ih
    rw [Trim.siblings,List.length_append]
    have n := head.bound.1
    have m := head.bound.2.1
    omega

theorem Executes.limit (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    time≤5665*units before.input jobs+980*(Trim.siblings before.input jobs).length := by
  have cost := run.bounds.2.2.2.1
  have upper := run.probes
  have lower := run.subperm.length_le
  omega

theorem sequence (start_ : Memo.Valid D h dir l r before f) (charged : Relay.Valid before.input wallet) (legal : Legal D h before.input jobs) :
    ∃after F new_ time peak k j skipped,Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped := by
  induction jobs generalizing before f wallet with
  | nil => exact ⟨before,_,_,_,_,_,_,_,.nil start_ charged⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_.ordinary _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,M,z,k,j,bad,head⟩ := invoke (s:=s) start_ charged legal slot rfl rfl rfl
    obtain ⟨after,_,_,_,_,_,_,_,run⟩ := ih head.valid (head.update ▸ head.charged) (head.update ▸ tail)
    exact ⟨after,_,_,_,_,_,_,_,.cons head run⟩


end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
