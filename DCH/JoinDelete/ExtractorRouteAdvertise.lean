module

public import DCH.JoinDelete.ExtractorRouteMark
import Mathlib.Tactic

/-! An allocation-free traversal sets visibility on the final report and returns the original packet pointer. -/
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

open Merger.Physical.BridgeCode (Script assign)

def saveList : Script 12 9 := BridgeCode.ops [.assignment (.copy 0 11),.assignment (.clear 1)]
def giveList : Script 12 9 := assign (.copy 11 0)

def advertise : Routine 12 9 := .seq 0 (saveList.code 0)
  (.seq 0 (JoinVisibility.exposePacket.bank 2) (giveList.code 0))

def Lit (h k : Storage) (xs : List Cell) :=
  ∀i,k.lookup i=if i∈xs.map Cell.base then (h.lookup i).map (fun r => Function.update r 4 (.ptr i))
    else h.lookup i

theorem advertise_runs (arg : src.reg 0=head xs) (chain : Chain src.heap 1 xs) :
    ∃dst,advertise.Runs src dst (5*xs.length+9) src.size ∧ dst.reg 0=head xs ∧
      Chain dst.heap 1 xs ∧ Lit src.heap dst.heap xs ∧ dst.size=src.size := by
  let u := (src.put 11 (src.reg 0)).put 1 .nil
  have setup : saveList.exec src=some u := rfl
  obtain ⟨t,go,keys,out,effect⟩ := JoinVisibility.exposePacket_runs
    (Store.base (K:=2) u) xs arg rfl chain
  let v := t.extend (Store.extra (R:=10) (K:=2) u)
  have run := JoinVisibility.exposePacket.bank_runs (Store.extra (R:=10) (K:=2) u) go
  rw [Store.extend_base] at run
  have done_ : giveList.exec v=some (v.put 0 (src.reg 0)) := rfl

  have all := Routine.seq_runs 0 (saveList.sound 0 setup).1
    (Routine.seq_runs 0 run (giveList.sound 0 done_).1)
  have size : v.size=src.size := congrArg Finset.card keys
  refine ⟨_,all.mono ?_ ?_,by simpa [Store.put] using arg,out,effect,size⟩
  · change 4+1+(5*xs.length+1+1+1)≤_
    omega
  · change max src.size (max src.size v.size)≤_
    omega

variable {H : Storage}
theorem Lit.bits (effect : Lit H k xs) (chain : Chain H 1 xs) (inside : ∀c∈xs,c.base∈h.keys) :
    Bits h H k := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [effect,ite_eq_right]
    intro hit
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
    exact hi (inside c hc)
  · intro i j ptr
    rw [effect,ite_eq_right]
    intro hit
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
    obtain ⟨r,lk,x,_⟩ := (Chain.hasPayload chain hc).2
    have a : rd H c.base 0=some (.scalar c.point.1) := Option.map_eq_some_iff.mpr ⟨_,lk,x⟩
    cases Option.some.inj (a.symm.trans ptr)
  intro i f _ ne
  unfold FingerTree.Code.read
  rw [effect]
  split
  · cases H.lookup i <;> simp [Function.update_of_ne ne]
  rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
