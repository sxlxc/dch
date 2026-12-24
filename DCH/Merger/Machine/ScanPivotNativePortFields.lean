module

public import DCH.Merger.Machine.ScanPivotNativePortUpdate
import Mathlib.Tactic

/-! Each host base has one pointer to its compact handle. Each visible compact handle has one pointer back to its issued name. Scan and bind walk pointer lists linearly. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

/-- A single extra field per live record. -/
abbrev Pointers := ℕ → ℕ

def byField (h : Storage) (f : Fin 9) (cur : Word) := match cur with
  | .ptr i => match FingerTree.Code.read h i f with
    | some (.ptr a) => a
    | _ => 0
  | _ => 0

def scan (h : Storage) (f : Fin 9) (cur : Word) : List Point → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 2; pure []
  | _::ps => do
    TimeM.tick 14
    let tail ← scan h f (Labelled.step h cur) ps
    pure (byField h f cur::tail)

theorem scan_spec {val : Cell → ℕ} {f : Fin 9}
    (chain : Chain h 1 (xs++ys)) (size : xs.length=L.length)
    (read : ∀x∈xs,FingerTree.Code.read h x.addr f=some (.ptr (val x))) :
    (scan h f (head (xs++ys)) L).ret=xs.map val ∧
    (scan h f (head (xs++ys)) L).time=14*L.length+2 := by
  induction xs generalizing L with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp size.symm
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases L with
    | nil => simp at size
    | cons p L =>
      have found := read x List.mem_cons_self
      obtain ⟨row,lk,_,next,_,rest⟩ := chain
      obtain ⟨past,clock⟩ := ih rest (Nat.succ.inj size) (fun y hy => read y (.tail _ hy))
      have after : Labelled.step h (.ptr x.addr)=head (xs++ys) := by
        simp [Labelled.step,FingerTree.Code.read,lk,next]
      have first : head ((x::xs)++ys)=.ptr x.addr := rfl
      simp only [first,scan,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
        TimeM.time_tick,byField,found,after,past,clock,List.length_cons,List.map_cons]
      exact ⟨trivial,by omega⟩

def bind (old : Pointers) : List ℕ → List ℕ → TimeM ℕ Pointers
  | i::is,j::js => do
    TimeM.tick 10
    let next ← bind old is js
    pure (Function.update next i j)
  | _,_ => do TimeM.tick 2; pure old

theorem bind_spec (old : Pointers) (key val : Point → ℕ) (L : List Point) :
    let a := bind old (L.map key) (L.map val)
    a.time=10*L.length+2 ∧
    (∀q∈L,(∀x∈L,key q=key x → q=x) → a.ret (key q)=val q) ∧
    (∀i,i∉L.map key → a.ret i=old i) := by
  induction L with
  | nil => exact ⟨rfl,by simp,fun _ _ => rfl⟩
  | cons p L ih =>
    obtain ⟨cost,good,off⟩ := ih
    simp only [List.map_cons,bind,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
      TimeM.time_tick,cost,List.length_cons]
    refine ⟨by omega,?_,?_⟩
    · intro q hq same
      by_cases eq : key q=key p
      · obtain rfl := same p List.mem_cons_self eq
        exact Function.update_self ..
      rw [Function.update_of_ne eq]
      exact good q ((List.mem_cons.mp hq).resolve_left fun e => eq (congrArg key e))
        (fun x hx => same x (.tail _ hx))
    · intro i no
      rw [Function.update_of_ne (fun eq => no (List.mem_cons.mpr (.inl eq)))]
      exact off i (fun m => no (.tail _ m))
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
