module

public import DCH.JoinDelete.ExtractorRouteFinish
import Mathlib.Tactic

/-! From both creations to the first exposed deletion. The returned slots are real published addresses. The costed request takes them as arguments. -/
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

variable {m n n' : Mem} {thirdRoot N V : ℕ} {init₀ init₁ : CallResult Cache}
local notation "pair_" => Initialized D m l₀ r thirdRoot oldSet_ R U N V n n' x y init₀ init₁
local notation "installed_" => (x.movedTo n'.heap)
local notation "last_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

theorem leaf_extend (leaf : Promote.Leaf D h l₀ xs) (ext : Extends h k) :
    Promote.Leaf D k l₀ xs :=
  ⟨leaf.thread.extend ext,SourceSplice.Extends.read ext leaf.count,
    leaf.points,leaf.bases,fun c hit => SourceSplice.Extends.read ext (leaf.index c hit)⟩

theorem Initialized.down (init : pair_) (leaf : Promote.Leaf D m.heap l₀ (leaf_))
    (entry : u.heap=n'.heap) (base : u.reg 0=.ptr pivot.base) (root : u.reg 1=.ptr l₀)
    (visible : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    Descent D m.heap installed_ y u l₀ pre pivot post R U false false := by
  obtain ⟨_,_,_,_,first,_,second⟩ := init.run
  have ext : Extends m.heap u.heap := by rw [entry];exact first.before.trans second.before
  refine ⟨init.open_pair,entry,leaf_extend leaf ext,?_,base,root,first.input,second.input,
    init.shape.1,init.shape.2,visible⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl|mem
  · exact SharedHandle.Retained.read_live leaf.count
  · exact leaf.thread.cells.live q mem

theorem Initialized.remove (init : pair_) (leaf : Promote.Leaf D m.heap l₀ (leaf_))
    (entry : u.heap=n'.heap) (base : u.reg 0=.ptr pivot.base) (root : u.reg 1=.ptr l₀)
    (visible : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    (∃i j,Selected m.heap installed_ y pivot.point i j) ∧
    ∀i j,Selected m.heap installed_ y pivot.point i j →
    ∃w t v x' y' ans out,Removed D m.heap installed_ y u l₀ pre pivot post R U false false
      i j w t v x' y' ans out ∧
    out.output=(last_).map y'.handle ∧ out.output.map (peek v.heap)=(last_).map some ∧
    Pair D (x'.movedTo v.heap) y' ∧
    spent ans out+potential (x'.movedTo v.heap) y'≤
      potential installed_ y+(rate (Port.revised Books.rate)+46)*(1+(last_).length) := by
  have down := init.down leaf entry base root visible
  refine ⟨down.select,?_⟩
  intro i j selected
  obtain ⟨w,t,v,x',y',ans,out,run⟩ := down.remove selected
  have paid := run.charge
  rw [run.calls.report,List.length_map] at paid
  exact ⟨w,t,v,x',y',ans,out,run,run.calls.report,run.calls.read,run.calls.ready,paid⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
