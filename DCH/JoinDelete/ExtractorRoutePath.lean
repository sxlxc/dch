module

public import DCH.JoinDelete.ExtractorRouteChild
import Mathlib.Tactic

/-! The two actual public replies supply the two checked ordinary-fork visits, with the exact time and unit counters. Both reports must be live for this path. -/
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

variable {a₀ a₁ : TraversalState Cache} {f g : Form} {live : Point → Bool}
  {x' : Site} {ans : CallResult Cache} {sib : Node Cache}

variable {far : Node Cache} {fg : Form} {out : CallResult Cache} {v : Local}
  {j : ℕ} {y' : Site}
local notation "up_" => parent x e d t
local notation "bottom_" => x.wrap e.side a₀ sib
local notation "middle_" => x'.advance e.side a₁ sib e.packet ans
local notation "branch_" => form e.side f g
local notation "before_" => y.wrap d bottom_ far
local notation "finish_" => y'.advance d middle_ far (e.output x.input) out

theorem Ascended.paid_path
    (run : Ascended D a₀.store a₁.store sib.store far.store x y e d u i j t v x' y' ans out)
    (geom : Ascend live a₀.store a₁.store sib.store far.store x y e d)
    (child : PaidAt live f a₀ e.point a₁ e.packet)
    (valid : a₀.tree.Valid layout) (fit : f.Fits true a₀.tree)
    (other : sib.Valid layout) (shape : g.Fits true sib)
    (last : far.Valid layout) (farFit : fg.Fits true far)
    (inner : ∀q∈e.output x.input,live q=true)
    (top : ∀q∈newlyVisible (a₀.store∪sib.store∪far.store) (a₁.store∪sib.store∪far.store),live q=true) :
    PaidAt live (form d branch_ fg) before_ e.point finish_
      (newlyVisible (a₀.store∪sib.store∪far.store) (a₁.store∪sib.store∪far.store)) := by
  have hit : e.point∈UpperChain (a₀.store∪sib.store) := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left (Finset.mem_union_left _ geom.present)
      (mem_vertexFinset.mpr (mem_upperChain.mp geom.hit))))
  have lower := run.lower.lift_child child valid fit other shape geom.low hit geom.first inner
  have pre : Valid D x := by
    obtain ⟨a,fields,z,act,_⟩ := run.lower
    exact prior act.executed
  obtain ⟨good,strong⟩ := wrap_valid pre valid fit other shape geom.low geom.first
  have union_ : (bottom_).store=a₀.store∪sib.store := forkAt_store ..
  have news : (up_).output (y.movedTo t.heap).input =
      newlyVisible (a₀.store∪sib.store∪far.store) (a₁.store∪sib.store∪far.store) :=
    geom.upper.2.2.2
  rw [←news]
  exact run.upper.lift_child lower good strong last farFit (by rw [union_];exact geom.high)
    (by rw [union_];exact geom.hit) (by rw [union_];exact geom.second)
    (by rw [news];exact top)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
