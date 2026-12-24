module

public import DCH.JoinDelete.ExtractorRouteBits
import Mathlib.Tactic

/-! Flag changes leave both managers, public locator stacks, owners and base links ready for subsequent calls. -/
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

theorem Bits.pin (fr : Bits h x.heap k) (old : Pin h x p l i) :
    Pin h (x.movedTo k) p l i := by
  refine ⟨⟨old.slot.external,?_⟩,(fr.fields _ 2 (by decide) (by decide)).trans old.owner,old.away⟩
  change rd k i 3=_
  rw [FingerTree.Code.read,fr.untouched _ old.away]
  exact old.slot.field

theorem Bits.site (fr : Bits h x.heap k) (old : Valid D x) (off : Spared h x y) :
    Valid D (x.movedTo k) ∧ Spared h (x.movedTo k) (y.movedTo k) := by
  have open_ : Spared h (x.movedTo k) (y.movedTo k) := by
    refine ⟨off.1,?_⟩
    intro q hit
    obtain ⟨j,pub,free,miss⟩ := off.2 q hit
    refine ⟨j,⟨pub.external,?_⟩,free,miss⟩
    change rd k j 3=_
    rw [FingerTree.Code.read,fr.untouched _ miss]
    exact pub.field
  refine ⟨moved old k (fun i used => fr.untouched i (fun hi => used (off.1 i hi))) ?_ ?_,open_⟩
  · obtain ⟨reg,es,pre,_⟩ := old.physical.resident.1.expose
    intro c hc
    exact fr.base ((List.mem_append.mp hc).elim (Chain.hasPayload pre.roots.leftSource.cells)
      (Chain.hasPayload pre.roots.rightSource.cells)).2
  · intro p hp
    obtain ⟨j,slot,_⟩ := open_.2 p hp
    exact ⟨j,slot⟩

theorem Bits.opened (fr : Bits h x.heap k) (old : OpenPair D h x y) :
    OpenPair D h (x.movedTo k) (y.movedTo k) := by
  obtain ⟨a,left⟩ := fr.site old.pair.left old.left
  rw [old.pair.same] at fr
  obtain ⟨b,right⟩ := fr.site old.pair.right old.right
  refine ⟨⟨a,b,rfl,old.pair.private_,old.pair.leftBases,old.pair.rightBases,?_,?_⟩,
    left,right,old.first,old.second⟩
  · intro p hp
    obtain ⟨i,s,f,_⟩ := left.2 p hp
    exact ⟨i,s,f⟩
  · intro p hp
    obtain ⟨i,s,f,_⟩ := right.2 p hp
    exact ⟨i,s,f⟩

theorem Bits.active (fr : Bits h x.heap k) (old : path_) :
    Active D h (x.movedTo k) (y.movedTo k) F slots l r l₀ xs R U sd d := by
  refine ⟨fr.opened old.pair,fr.leaf old.object,old.inside,
    fun c hc => (fr.fields _ 2 (by decide) (by decide)).trans (old.owners c hc),?_,
    old.clear,?_,old.lower,old.upper,old.first,old.second,old.cover⟩
  · intro q hq
    have ix := old.index _ hq
    have stack := fr.stack ix.stack
    exact ⟨fr.base ix.base,stack,fun i hi =>
      ⟨JoinFork.stack_live stack i hi,(ix.free _ hi).2⟩⟩
  intro q hq hit
  obtain ⟨i,tail,a,z⟩ := old.path _ hq hit
  refine ⟨i,tail,fr.pin a,?_⟩
  rcases z with z|⟨seen,j,b,eq⟩
  · exact .inl z
  rw [old.pair.pair.same] at fr
  exact .inr ⟨seen,j,fr.pin b,eq⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
