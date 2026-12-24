module

public import DCH.JoinDelete.ExtractorRouteReports
import Mathlib.Tactic

/-! Stacks shared by both sites survive both replacements and avoid both new outputs. -/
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
variable {slots : Point → List ℕ} {F : Finset Point} {node : ℕ} {c : Cell}
  {W : Word} {x' y' : Site}

local notation "base_" => (Cell.mk 0 (D.base p) p)

structure Indexed (D : Physical.Directory) (x y : Site) (slots : Point → List ℕ)
    (p : Point) : Prop where
  base : Base x.heap ⟨0,D.base p,p⟩
  stack : Stack x.heap (D.base p) (slots p)
  free : ∀j∈D.base p::slots p,SharedAt x y j

def Index (D : Physical.Directory) (x y : Site) (slots : Point → List ℕ) (F : Finset Point) :=
  ∀p∈F,Indexed D x y slots p

theorem Passed.indexed (fr : Passed x y x' y' A B) (old : Indexed D x y slots p) :
    Indexed D x' y' slots p ∧ ∀j∈D.base p::slots p,j∉A.map Cell.addr ∧ j∉B.map Cell.addr := by
  refine ⟨⟨?_,old.stack.transport (fun j h => fr.still (old.free _ h)),
    fun _ h => (fr.rows _ (old.free _ h)).1⟩,fun _ h => (fr.rows _ (old.free _ h)).2.2⟩
  obtain ⟨row,lk,a,b⟩ := old.base
  exact ⟨row,(fr.rows _ (old.free _ List.mem_cons_self)).2.1.trans lk,a,b⟩

theorem Indexed.tag (old : Indexed D x y slots p)
    (hit : i∈D.base p::slots p) : PointsAt x.heap i p :=
  tagged (c:=base_) old.stack old.base hit

theorem Indexed.flip (old : Indexed D x y slots p) (same : x.heap=y.heap) : Indexed D y x slots p := by
  refine ⟨by rw [←same];exact old.base,by rw [←same];exact old.stack,?_⟩
  intro j hj
  obtain ⟨hit,left,right⟩ := old.free j hj
  exact ⟨by rw [←same];exact hit,right,left⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
