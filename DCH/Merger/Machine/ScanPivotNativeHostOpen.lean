module

public import DCH.Merger.Machine.ScanPivotNativeHostStrip
import Mathlib.Tactic

/-! Both guard addresses are obtained by constant-time loads. The two border addresses live in otherwise unused directory fields. -/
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

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

def Bounds (h : Storage) (dir head_ stop : ℕ) :=
  FingerTree.Code.read h dir 1=some (.ptr head_) ∧ FingerTree.Code.read h dir 7=some (.ptr stop)

def reach (src : Fin 10) (field : Fin 9) (dst : Fin 10) : Small :=
  .branch (.equal src 0) (load 9 field dst) (load src 7 dst)

theorem reach_exec {src dst : Fin 10} {f : Fin 9}
    (nil_ : s.reg 0=.nil) (root : s.reg 9=.ptr dir)
    (at_ : s.reg src=Publish.encode loc edge)
    (dir_ : FingerTree.Code.read s.heap dir f=some (.ptr i))
    (item : ∀q∈edge,FingerTree.Code.read s.heap (loc q) 7=some (.ptr (name q))) :
    (reach src f dst).exec s=some (s.put dst (.ptr ((edge.map name).getD i))) := by
  cases edge with
  | none =>
    have test : (Comparison.equal src 0).target s=some true := by
      simp [Comparison.target,at_,nil_,Publish.encode]
    rw [reach,Script.exec,test]
    exact load_exec root dir_
  | some q =>
    have test : (Comparison.equal src 0).target s=some false := by
      simp [Comparison.target,at_,nil_,Publish.encode]
    rw [reach,Script.exec,test]
    exact load_exec at_ (item _ rfl)

def enter : Small := .seq (reach 4 1 6) (.seq (reach 5 7 7) (load 6 6 6))

theorem enter_exec
    (nil_ : s.reg 0=.nil) (root : s.reg 9=.ptr dir)
    (lo : s.reg 4=Publish.encode loc left.getLast?)
    (hi : s.reg 5=Publish.encode loc right.head?)
    (dir_ : Bounds s.heap dir head_ stop)
    (item : Back s.heap name loc (left++right))
    (next_ : FingerTree.Code.read s.heap (low name left head_) 6=
      some (nextAt (arc.map name) (.ptr (high name right stop)))) :
    ∃t,enter.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 7=.ptr (high name right stop) ∧
      t.reg 6=nextAt (arc.map name) (.ptr (high name right stop)) ∧
      ∀j : Fin 10,j∈[0,4,5,9] → t.reg j=s.reg j := by
  let a := s.put 6 (.ptr (low name left head_))
  let b := a.put 7 (.ptr (high name right stop))
  let t := b.put 6 (nextAt (arc.map name) (.ptr (high name right stop)))
  have first : (reach 4 1 6).exec s=some a := reach_exec nil_ root lo dir_.1
    (fun _ m => item _ (List.mem_append_left _ (List.mem_of_mem_getLast? m)))
  have second : (reach 5 7 7).exec a=some b := reach_exec (s:=a) nil_ root hi dir_.2
    (fun _ m => item _ (List.mem_append_right _ (List.mem_of_mem_head? m)))
  have third : (load 6 6 6).exec b=some t := load_exec (s:=b) rfl next_
  refine ⟨t,?_,rfl,rfl,rfl,?_⟩
  · simp only [enter,Script.exec,first,second,third,Option.bind_some]
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
