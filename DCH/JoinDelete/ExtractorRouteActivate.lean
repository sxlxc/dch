module

public import DCH.JoinDelete.ExtractorRouteCatalog
import Mathlib.Tactic

/-! Creation yields the reusable path with enough credit for later publication. -/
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

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ} {R U S : Finset Point}
  {init₀ init₁ : CallResult Cache} {slots : Point → List ℕ}
local notation "init_" => Initialized D m l r thirdRoot (leafPoints xs) R U N V n n' x y init₀ init₁
local notation "wired_" => Wired D m l r thirdRoot (leafPoints xs) R U N V slots n n' k' x y init₀ init₁
local notation "lowSite_" => (x.movedTo k'.heap)
local notation "topSite_" => (y.movedTo k'.heap)

open Paper.Refresh
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "next_" => Active D m.heap lowSite_ topSite_ pool_
  (added (added slots A) B) l' r' l xs R U false false

theorem Wired.activate (init : wired_) (leaf : Promote.Leaf D m.heap l xs)
    (owners : Owners m.heap l xs) (old : Based D m.heap pool_ slots)
    (clear : Clear pool_ slots l xs) :
    ∃l' r' A B,Attached D m.heap (x.movedTo n'.heap) y n' l' r' (leafPoints xs∪R) U A B slots k' ∧
    Active D m.heap lowSite_ topSite_ pool_ (added (added slots A) B) l' r' l xs R U false false ∧
    setupTime init₀ init₁ A B+equity lowSite_ topSite_≤(birthRate Books.rate+96)*(1+N+V) := by
  obtain ⟨l',r',A,B,act,fee⟩ := init.fullDeposit
  obtain ⟨_,_,_,_,first,_,second⟩ := init.init.run
  have inside (a) (ha : a∈l::xs.map Cell.addr) : a∈m.heap.keys := by
    rcases List.mem_cons.mp ha with rfl|mem
    · exact SharedHandle.Retained.read_live leaf.count
    · exact leaf.thread.cells.live _ mem
  have space := (clear.grow inside act.setup.newA).grow inside act.setup.newB
  refine ⟨l',r',A,B,act,⟨act.open_,act.leaf leaf,inside,?_,act.catalog old,space,
    act.addedPath,first.input,second.input,init.init.shape.1,init.init.shape.2,
    Finset.Subset.refl _⟩,fee⟩
  intro q hq
  have prev := owners q hq
  exact (act.owner (SharedHandle.Retained.read_live prev)).trans (SourceSplice.Extends.read act.setup.old prev)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
