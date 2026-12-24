module

public import DCH.Merger.Machine.ScanPivotNativeTrimStep
public import DCH.Merger.Machine.ScanPivotNativeZigSequence
import Mathlib.Tactic

/-! Composing disjoint Replace from creation, with arbitrary side switches. The entire traversal bill is a subpermutation of the sibling inputs taken in sequence. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

open History

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → List Request → State → ℕ → ℕ → List Point → Prop
  | nil {s : State} (valid : s.Valid D h dir l r) : Executes D h dir l r s [] s 0 s.heap.keys.card []
  | cons {s u t : State} {e : Request} {es : List Request} {a b : Local} {i time peak : ℕ}
      {xs ys : List Point}
      (head : Invoked D h dir l r s e u a b i xs)
      (tail : Executes D h dir l r u es t time peak ys) :
      Executes D h dir l r s (e::es) t (clock e s.input xs+time) (max (a.size+e.volume s.input) peak) (xs++ys)

variable {before after : State} {jobs : List Request} {time peak : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before jobs after time peak skipped) :
    after.Valid D h dir l r ∧ after.input=final before.input jobs ∧
    time≤1166*units before.input jobs+320*skipped.length ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok => exact ⟨ok,rfl,by simp [units],by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak xs ys head _ ih =>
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

def siblings : Inputs → List Request → List Point
  | _,[] => []
  | I,e::es => I.side (!e.side) ++ siblings (e.next I) es

theorem Executes.subperm (run : Executes D h dir l r before jobs after time peak skipped) :
    skipped.Subperm (siblings before.input jobs) := by
  induction run with
  | nil ok => exact .refl _
  | @cons s u t e es a b i time peak xs ys head _ ih =>
    rw [head.update] at ih
    have bound := head.receipt.bound
    exact (List.Nodup.subperm bound.1 bound.2.1).append ih

theorem Executes.limit (run : Executes D h dir l r before jobs after time peak skipped) :
    time≤1166*units before.input jobs+320*(siblings before.input jobs).length :=
  run.bounds.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 320 run.subperm.length_le) _)

theorem sequence (start_ : before.Valid D h dir l r) (legal : Legal D h before.input jobs) :
    ∃after time peak skipped,Executes D h dir l r before jobs after time peak skipped := by
  induction jobs generalizing before with
  | nil => exact ⟨before,_,_,_,.nil start_⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_ _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,bad,head⟩ := invoke (s:=s) start_ legal slot rfl rfl rfl
    obtain ⟨after,_,_,_,run⟩ := ih head.valid (head.update ▸ tail)
    exact ⟨after,_,_,_,.cons head run⟩

variable {S T : Finset Point}

theorem fork_sequence (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Legal D m.heap (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let total := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell) (c : Init.Primed m.heap n.heap D I dir out)
      (after : State) (time peak : ℕ) (skipped : List Point),
      Init.fork.Runs m n (170*total+204) (m.size+3*total+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Executes D m.heap dir c.l c.r (initial c) jobs after time peak skipped ∧
      after.Valid D m.heap dir c.l c.r ∧ after.input=final I jobs ∧
      170*total+204+time≤1166*(1+total+units I jobs)+320*skipped.length ∧
      max (m.size+3*total+4) peak ≤ m.size+3*total+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,out,run,root,hull,⟨c⟩,_⟩ := Init.fork_runs m lhs rhs a b leftReg rightReg
  have start_ : (initial c).Valid D m.heap dir c.l c.r :=
    start_session c (hull.points.trans (inputsAt_visible _ _ _).symm)
  obtain ⟨after,time,peak,skip,path⟩ := sequence start_ legal
  obtain ⟨ok,eq,paid,cap,size⟩ := path.bounds
  refine ⟨n,node,dir,out,c,after,time,peak,skip,run,root,hull,path,ok,eq,?_,?_,size⟩
  · change time≤1166*units (inputsAt false S T) jobs+320*skip.length at paid
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at cap
    have hs := run.output_size
    omega


end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
