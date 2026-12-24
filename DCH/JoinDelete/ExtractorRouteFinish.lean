module

public import DCH.JoinDelete.ExtractorRouteRemove
import Mathlib.Tactic

/-! The two-level result is a checked deletion on the actual leaf and ordinary forks when neither report contains a marked record. -/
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

variable {sib far : Node Cache} {g fg : Form}

local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

theorem Removed.paid (run : removed_)
    (siblings : sib.store=R) (outer : far.store=U)
    (other : sib.Valid layout) (shape : g.Fits true sib)
    (last : far.Valid layout) (farFit : fg.Fits true far)
    (inner : ∀q∈newlyVisible (oldSet_∪R) (newSet_∪R),live q=true)
    (top : ∀q∈news_,live q=true) (time units_ : ℕ) :
    PaidAt live (form d (form sd .leaf g) fg)
      (y.wrap d (x.wrap sd (atLeaf (leaf_) time units_) sib) far) pivot.point
      (y'.advance d (x'.advance sd (atLeaf (without_) time (units_+1)) sib [] ans) far
        (newlyVisible (oldSet_∪R) (newSet_∪R)) out) news_ := by
  subst R U
  have geom := run.descent.after live w.heap
  have step := paid_leaf run.descent.leaf live time units_
  have living : ∀q∈(erase_).output (first_).input,live q=true := by
    rw [geom.child.2.2.2];exact inner
  have path := Ascended.paid_path (a₀:=atLeaf (leaf_) time units_)
    (a₁:=atLeaf (without_) time (units_+1)) (e:=eraseAt sd pivot.point)
    (d:=d) (sib:=sib) (far:=far) (f:=.leaf)
    run.calls geom step (leaf_valid run.descent.leaf) True.intro other shape last farFit living top
  rw [geom.child.2.2.2] at path
  exact path

theorem Removed.final_output (run : removed_) :
    out.output=(news_).map y'.handle ∧ out.output.map (peek v.heap)=(news_).map some ∧
    (∀q∈y.input.visible,q∈y'.input.visible → y'.handle q=y.handle q) ∧
    Pair D (x'.movedTo v.heap) y' :=
  ⟨run.calls.report,run.calls.read,run.calls.upper.public.2.2.2,run.calls.ready⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
