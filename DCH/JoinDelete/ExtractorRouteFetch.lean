module

public import DCH.JoinDelete.ExtractorRouteRead
import Mathlib.Tactic

/-! A point base suffices to locate the leaf and both merger slots before the splice. -/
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

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

open Merger.Physical.BridgeCode (Atom)
abbrev Entry := Store (10+2) 9

def fetchSlots : Script (10+2) 9 :=
  BridgeCode.ops [.read 0 2 1,.read 0 5 10,.read 10 5 11]

theorem fetchSlots_runs {s : Entry} {base : ℕ} (atPoint : s.reg 0=.ptr base)
    (leaf : FingerTree.Code.read s.heap base 2=some (.ptr l₀))
    (top : FingerTree.Code.read s.heap base 5=some (.ptr j))
    (low : FingerTree.Code.read s.heap j 5=some (.ptr i)) :
    ∃u : Local, (fetchSlots.code 0).Runs s (u.extend (saved i j)) 6 s.size ∧
      u.heap=s.heap ∧ u.reg 0=.ptr base ∧ u.reg 1=.ptr l₀ := by
  obtain ⟨row,lk,h₁⟩ := fetch leaf
  obtain ⟨row',lk',h₂⟩ := fetch top
  rw [lk] at lk'
  obtain rfl := Option.some.inj lk'
  obtain ⟨next,lk₂,h₃⟩ := fetch low
  let t : Entry := ((s.put 1 (.ptr l₀)).put 10 (.ptr j)).put 11 (.ptr i)
  have go : fetchSlots.exec s=some t := by
    simp [fetchSlots,BridgeCode.ops,Script.exec,Atom.exec,Store.put,Function.update,
      atPoint,lk,lk₂,h₁,h₂,h₃,t]
  have extra : Store.extra (R:=10) (K:=2) t=saved i j := by
    funext z
    fin_cases z <;> rfl
  refine ⟨Store.base (K:=2) t,?_,rfl,atPoint,rfl⟩
  rw [←extra,Store.extend_base]
  exact (fetchSlots.sound 0 go).1

def locateAndErase : Routine (10+2) 9 :=
  .seq 0 (fetchSlots.code 0) (.seq 0 (Promote.program.bank 2) (enter.code 0))

theorem Removed.erase (run : removed_) {s : Entry}
    (fetch_ : (fetchSlots.code 0).Runs s (u.extend (saved i j)) 6 s.size)
    (same : u.heap=s.heap) :
    locateAndErase.Runs s (prepared w i j) 50 s.size := by
  have eq : u.size=s.size := congrArg Finset.card (congrArg Finmap.keys same)
  have size := run.size
  exact (Routine.seq_runs 0 fetch_ (Routine.seq_runs 0 run.splice run.enter_)).mono
    (by decide) (by omega)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
