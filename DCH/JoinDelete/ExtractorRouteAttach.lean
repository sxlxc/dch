module

public import DCH.JoinDelete.ExtractorRouteRegions
import Mathlib.Tactic

/-! Read the lower header at the fork, attach its output to the existing stacks, then attach the upper output. Both walks reuse the two caches. -/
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

open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

variable {n : Mem} {U : Finset Point}
local notation "levels_" => Levels D h x y n l r S U A B

open Merger.Physical.BridgeCode (load Atom Script)
def lowerHeader : Script 16 9 := load 13 3 12

def attachBoth : Routine 16 9 :=
  .seq 0 (lowerHeader.code 0) (.seq 0 (JoinFork.attach 12) (JoinFork.attach 13))

structure Attached (D : Physical.Directory) (h : Storage) (x y : Site)
    (n : Mem) (l r : ℕ) (S U : Finset Point) (A B : List Cell) (slots : Point → List ℕ)
    (m : Mem) : Prop where
  setup : Levels D h x y n l r S U A B
  runs : attachBoth.Runs n m (32*(A.length+B.length)+53) n.size
  size : m.size=n.size
  changed : ∃k,BatchFrame n.heap k slots A ∧ (∀c∈A,After k slots l c) ∧
    BatchFrame k m.heap (added slots A) B
  published : ∀c∈B,After m.heap (added slots A) r c
  open_ : OpenPair D h (x.movedTo m.heap) (y.movedTo m.heap)
  root : m.reg 13=.ptr r

theorem Levels.attach (setup : levels_) (prior : Earlier D h S U slots) :
    ∃m, Attached D h x y n l r S U A B slots m := by
  obtain ⟨row,lk,child⟩ := fetch setup.child
  let a := n.put 12 (.ptr l)
  have go : lowerHeader.exec n=some a := by
    simp [lowerHeader,load,Script.exec,Atom.exec,setup.root,lk,child,a]
  obtain ⟨lowA,lowB,free⟩ := setup.lower_spare prior
  have stack_ := fun q hq => JoinFork.stack_extend (setup.first_stack prior q hq) setup.old
  obtain ⟨k,first,fr,pushed,_,regs⟩ :=
    JoinFork.attach_runs 12 a D S A l slots setup.first setup.left stack_ free rfl
  have size : k.size=n.size := congrArg Finset.card fr.keys
  have high : k.reg 13=.ptr r := (regs 13 (by decide)).trans setup.root

  have hull : JoinVisibility.HullList D k.heap (S∪U) B :=
    ⟨(fr.thread setup.second).cells,setup.right.points,setup.right.handles⟩
  obtain ⟨highA,highB,fresh⟩ := setup.upper_spare prior
  obtain ⟨m,last,post,linked,_,saved⟩ :=
    JoinFork.attach_runs 13 k D (S∪U) B r (added slots A) (fr.thread setup.second) hull
      (setup.new_stack prior fr pushed) fresh high
  have open_ := setup.opened.attach
    (k:=k.heap) (by rw [setup.heap];exact fr) lowA lowB
  have done_ := open_.attach (slots:=added slots A) (xs:=B) post highA highB
  refine ⟨m,setup,?_,(congrArg Finset.card post.keys).trans size,⟨_,fr,pushed,post⟩,linked,done_,
    (saved 13 (by decide)).trans high⟩
  have combined := Routine.seq_runs 0 (lowerHeader.sound 0 go).1 (Routine.seq_runs 0 first last)
  refine combined.mono ?_ ?_
  · change 1+1+(32*A.length+25+1+(32*B.length+25))≤_
    omega
  · change max n.size (max n.size k.size)≤n.size
    simp [size]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
