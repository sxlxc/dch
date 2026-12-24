module

public import DCH.JoinDelete.ExtractorRouteNewPins
import Mathlib.Tactic

/-! Every old leaf pin which remains visible stays on its base path after both publication walks. -/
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

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

theorem Step.constant (call : Step D x e u t i x' ans) (seen : p∈x.input.visible) :
    x'.handle p=x.handle p := by
  obtain ⟨_,_,_,act,rfl⟩ := call
  exact act.executed.changed.stable p (upperVertices_subset _ (mem_upperChain.mp seen))

theorem Restored.shared (post : restored_) (frame : passed_)
    {a : ℕ} (hit : SharedAt first_ other_ a) :
    x'.free a ∧ y'.free a ∧
    ∀f : Fin 9,f≠4 → f≠5 → FingerTree.Code.read dst.heap a f=FingerTree.Code.read w.heap a f := by
  obtain ⟨_,fr,_,last,_⟩ := post.change
  obtain ⟨live,_,left,right⟩ := frame.rows _ hit
  refine ⟨live.2.1,live.2.2,?_⟩
  intro f h₁ h₂
  by_cases eq : f=2
  · subst f
    exact (last.owner _ right).trans ((fr.owner _ left).trans (frame.still hit _))
  exact (last.fields _ _ eq h₁ h₂).trans ((fr.fields _ _ eq h₁ h₂).trans (frame.still hit _))

theorem Removed.path (run : removed_) (frame : passed_) (post : restored_)
    (old : OnPath h x y l r slots oldSet_ R U)
    (prior : Index D first_ other_ slots F) (cover : oldSet_⊆F) :
    OnPath client_ (x'.movedTo dst.heap) (y'.movedTo dst.heap) l r
      (added (added slots A) B) newSet_ R U := by
  have small := (run.descent.geometry (fun _ => true)).removal.subset
  obtain ⟨a,b⟩ := post.addedPair
  refine old.advance small ?_ ?_ a b
  · intro q hq seen j mem pin
    obtain ⟨off,_,same⟩ := post.shared frame ((prior _ (cover (small hq))).free _ (.tail _ mem))
    have vis : q∈x.input.visible := by rw [run.descent.lower,inputsAt_visible];exact seen
    have names : x'.handle q=x.handle q := run.calls.lower.constant vis
    have rd (f) (a : f≠4) (b : f≠5) :
        FingerTree.Code.read dst.heap j f=FingerTree.Code.read x.heap j f := by
      rw [same f a b,FingerTree.Code.read,FingerTree.Code.read,run.preserve.rows j pin.away]
    refine ⟨⟨off,?_⟩,(rd _ (by decide) (by decide)).trans pin.owner,
      fun hit => pin.away (restricted_keys.mp hit).1⟩
    change FingerTree.Code.read dst.heap j 3=some (.ptr (x'.handle q))
    rw [names];exact (rd _ (by decide) (by decide)).trans pin.slot.field
  · intro q hq seen j mem pin
    obtain ⟨_,off,same⟩ := post.shared frame ((prior _ (cover (small hq))).free _ (.tail _ mem))
    have vis : q∈y.input.visible := by rw [run.descent.upper,inputsAt_visible];exact seen
    have names : y'.handle q=y.handle q := run.calls.upper.constant vis
    have rd (f) (a : f≠4) (b : f≠5) :
        FingerTree.Code.read dst.heap j f=FingerTree.Code.read y.heap j f := by
      rw [same f a b,FingerTree.Code.read,FingerTree.Code.read,run.preserve.rows j pin.away,
        run.descent.open_.pair.same]
    refine ⟨⟨off,?_⟩,(rd _ (by decide) (by decide)).trans pin.owner,
      fun hit => pin.away (restricted_keys.mp hit).1⟩
    change FingerTree.Code.read dst.heap j 3=some (.ptr (y'.handle q))
    rw [names];exact (rd _ (by decide) (by decide)).trans pin.slot.field

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
