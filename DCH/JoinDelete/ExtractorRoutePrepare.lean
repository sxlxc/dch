module

public import DCH.JoinDelete.ExtractorRouteDarken
import Mathlib.Tactic

/-! Keep the third root in a caller register across the first merger constructor. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

open BridgeCode (assign Script)
variable {m n : Mem} {thirdRoot l' r' : ℕ} {third : List Cell}
local notation "all_" => (xs++B++third)
local notation "heads_" => (localVisible (leafPoints xs) R U)
local notation "extra_" => (fun _ : Fin 1 => Word.ptr thirdRoot)

def prepare : Routine (16+1) 9 :=
  .seq 0 ((assign (.copy 16 14)).code 0) (darkenAll.bank 1)

theorem prepare_runs (lhs : Thread m.heap l xs)
    (rhs : Thread m.heap r B) (last : Thread m.heap thirdRoot third)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) :
    ∃n : Mem,prepare.Runs (m.extend extra_) (n.extend extra_) (5*(all_).length+37) m.size ∧
      Dark m.heap n.heap all_ ∧ Bits m.heap m.heap n.heap ∧ n.size=m.size ∧
      n.reg 12=.ptr l ∧ n.reg 15=.ptr r := by
  let a := m.put 14 (.ptr thirdRoot)
  have setup : (assign (.copy 16 14)).exec (m.extend extra_)=some (a.extend extra_) := by
    change some ((m.extend extra_).put 14 (.ptr thirdRoot))=some (a.extend extra_)
    simp only [Store.put,Store.extend,Store.mk.injEq,Option.some.injEq,a,and_true]
    funext i
    fin_cases i <;> rfl
  obtain ⟨n,run,dark,bits,size,left,right,_⟩ := darkenAll_runs (m:=a) lhs rhs last leftReg rightReg rfl
  have first := ((assign _).sound 0 setup).1
  have full := Routine.seq_runs 0 first (darkenAll.bank_runs extra_ run)
  refine ⟨n,full.mono ?_ (max_le (le_refl _) (le_refl _)),dark,bits,size,left,right⟩
  change 1+1+(5*(all_).length+35)≤_
  omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
