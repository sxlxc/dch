module

public import DCH.Merger.Machine.ScanPivotNativeDuoStep
import Mathlib.Tactic

/-! Visibility determines the admissible side, so an edit to the right of the fixed base needs only a check at the moving maximum. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History

def Edits (d : Bool) (b : Point) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Allowed I d b e.point e.packet ∧ Edits d b (e.next I) es

variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

theorem deletes (I : Inputs)
    (del : ∀e∈jobs,b.1<e.point.1 ∧ e.packet=[]) :
    Edits d b I jobs := by
  induction jobs generalizing I with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨lt,empty⟩ := del e List.mem_cons_self
    exact ⟨⟨lt,fun _ => empty⟩,ih _ (fun z hz => del z (List.mem_cons_of_mem _ hz))⟩

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) (d : Bool) (b : Point) :
    History.State → Mate → Wallet → Point → List Request → History.State → Mate → Wallet → Point → ℕ → ℕ → Prop
  | nil {s : History.State} {f : Mate} {wallet : Wallet} {u : Point}
      (valid : Memo.Valid D h dir l r s f) (tracked : Tracked s.input d b u wallet) :
      Executes D h dir l r d b s f wallet u [] s f wallet u 0 s.heap.keys.card
  | cons {s u t : History.State} {e : Request} {es : List Request} {a z : Local} {i time peak k : ℕ}
      {f M F : Mate} {c w q : Wallet} {x y v : Point}
      (head : Invoked D h dir l r d b s e u a z i f c M w x y k)
      (tail : Executes D h dir l r d b u M w y es t F q v time peak) :
      Executes D h dir l r d b s f c x (e::es) t F q v
        (clock e s.input k+time) (max (a.size+e.volume s.input) peak)

theorem Executes.bounds (run : Executes D h dir l r d b before f wallet u jobs after F new_ v time peak) :
    Memo.Valid D h dir l r after F ∧ Tracked after.input d b v new_ ∧ after.input=final before.input jobs ∧
    time+stock after.input d v new_≤stock before.input d u wallet+4390*units before.input jobs ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok charge => exact ⟨ok,charge,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a z i time peak k f M F c w q x y v head _ ih =>
    obtain ⟨valid,charge,eq,bound,cap,size⟩ := ih
    rw [head.update] at eq bound cap size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    have init : a.size=s.heap.keys.card := by simp [Store.size,head.input]
    refine ⟨valid,charge,eq,?_,?_,?_⟩
    · rw [units,Request.units,clock]
      have fee := head.fee
      omega
    · rw [volume];omega
    · rw [volume,List.length_cons];omega

theorem permitted (track : Tracked I d b u wallet) (edit : LegalReplace I g p L)
    (off : exclusive I) (h : Allowed I d b p L) : Permitted I d b u g p L := by
  unfold Permitted
  split
  · rename_i side
    exact side ▸ h
  · rename_i other
    by_contra! early
    obtain ⟨_,shelter⟩ := track.shelter off (h.1.trans_le early)
    exact other (unique_owner off edit.present
      (shelter.source track.valid off edit.exposed h.1 early))

theorem sequence (start_ : Memo.Valid D h dir l r before f)
    (charged : Tracked before.input d b u wallet)
    (legal : Zig.Legal D h before.input jobs) (path : Edits d b before.input jobs) :
    ∃after F new_ v time peak,Executes D h dir l r d b before f wallet u jobs after F new_ v time peak := by
  induction jobs generalizing before f wallet u with
  | nil => exact ⟨before,_,_,_,_,_,.nil start_ charged⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨perm,rest⟩ := path
    obtain ⟨i,slot⟩ := Session.slots start_.ordinary _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,M,z,v,k,head⟩ := invoke (s:=s) start_ charged legal slot (permitted charged legal.edit (was_exclusive legal.away legal.exclusive) perm) rfl rfl rfl
    obtain ⟨after,_,_,_,_,_,run⟩ := ih head.valid (head.update ▸ head.charged)
      (head.update ▸ tail) (head.update ▸ rest)
    exact ⟨after,_,_,_,_,_,.cons head run⟩

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
