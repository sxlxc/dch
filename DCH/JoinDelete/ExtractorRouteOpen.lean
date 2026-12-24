module

public import DCH.JoinDelete.ExtractorRoutePath
public import DCH.JoinDelete.ExtractorPromoteLeaf
import Mathlib.Tactic

/-! Separate the pre-creation leaf rows from both caches and their published slots. A leaf edit may alter these rows while preserving shared coordinate payloads. -/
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

/-- The original client holds a set of rows and chooses the two
published slots used in a descent. Neither slot belongs to those rows. -/
def Spared (h : Storage) (x y : Site) :=
  (∀j∈h.keys,x.free j) ∧
  ∀q∈x.input.visible,∃j,x.Slot q j ∧ y.free j ∧ j∉h.keys

structure OpenPair (D : Physical.Directory) (h : Storage) (x y : Site) : Prop where
  pair : Pair D x y
  left : Spared h x y
  right : Spared h y x
  first : Bases D x x.dir
  second : Bases D y y.dir

theorem Initialized.open_pair {m n n' : Mem} {thirdRoot V N : ℕ}
    {S R U : Finset Point} {ans out : CallResult Cache}
    (init : Initialized D m l r thirdRoot S R U N V n n' x y ans out) :
    OpenPair D m.heap (x.movedTo n'.heap) y := by
  obtain ⟨_,_,_,_,child,_,top⟩ := init.run
  have ext : Extends x.heap n'.heap := by rw [child.heap];exact top.before
  have old (j) (mem : j∈m.heap.keys) : j∈n.heap.keys := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    exact Finmap.mem_of_lookup_eq_some (child.before _ _ lk)
  refine ⟨init.state,⟨child.shared.physical.private_,?_⟩,
    ⟨fun _ hj => top.shared.physical.private_ _ (old _ hj),?_⟩,child.owned,top.owned⟩
  · intro p hp
    obtain ⟨j,slot,off⟩ := child.fresh p hp
    have mem : j∈n.heap.keys := by rw [←child.heap];exact SharedHandle.Retained.read_live slot.field
    exact ⟨j,Slot.extend (x:=x) slot ext,top.shared.physical.private_ j mem,off⟩
  · intro p hp
    obtain ⟨j,slot,off⟩ := top.fresh p hp
    refine ⟨j,slot,child.shared.outside_free ?_,fun hj => off (old j hj)⟩
    change j∉x.heap.keys
    rw [child.heap];exact off

structure Preserved (h old now : Storage) : Prop where
  rows : ∀i∉h.keys,now.lookup i=old.lookup i
  coords : ∀c,Base old c → now.lookup c.base=old.lookup c.base

theorem Preserved.slot (keep : Preserved h x.heap k)
    {j : ℕ} (slot : x.Slot p j) (off : j∉h.keys) :
    (x.movedTo k).Slot p j := by
  refine ⟨slot.external,?_⟩
  change FingerTree.Code.read k j 3=some (.ptr (x.handle p))
  unfold FingerTree.Code.read
  rw [keep.rows j off]
  exact slot.field

theorem Preserved.lifted (keep : Preserved h x.heap k)
    (old : Valid D x) (off : Spared h x y) :
    Valid D (x.movedTo k) ∧ Spared h (x.movedTo k) (y.movedTo k) := by
  have outside : Spared h (x.movedTo k) (y.movedTo k) := by
    refine ⟨off.1,?_⟩
    intro q hit
    obtain ⟨j,slot,free,miss⟩ := off.2 q hit
    exact ⟨j,keep.slot slot miss,free,miss⟩
  refine ⟨moved old k (fun i used => keep.rows i (fun hit => used (off.1 i hit))) ?_ ?_,outside⟩
  · obtain ⟨reg,es,pre,_⟩ := old.physical.resident.1.expose
    intro c hc
    have base := ((List.mem_append.mp hc).elim (Chain.hasPayload pre.roots.leftSource.cells)
      (Chain.hasPayload pre.roots.rightSource.cells)).2
    have moved_ := keep.coords _ base
    obtain ⟨row,lk,u,v⟩ := base
    exact ⟨row,moved_.trans lk,u,v⟩
  · intro p hp
    obtain ⟨j,slot,_⟩ := outside.2 p hp
    exact ⟨j,slot⟩

theorem OpenPair.after (old : OpenPair D h x y) (keep : Preserved h x.heap k) :
    OpenPair D h (x.movedTo k) (y.movedTo k) := by
  obtain ⟨left,spare⟩ := keep.lifted old.pair.left old.left
  have other : Preserved h y.heap k := by rw [←old.pair.same];exact keep
  obtain ⟨right,free⟩ := other.lifted old.pair.right old.right
  refine ⟨⟨left,right,rfl,old.pair.private_,old.pair.leftBases,old.pair.rightBases,?_,?_⟩,
    spare,free,old.first,old.second⟩
  · intro p hp
    obtain ⟨i,slot,off,_⟩ := spare.2 p hp
    exact ⟨i,slot,off⟩
  · intro p hp
    obtain ⟨i,slot,off,_⟩ := free.2 p hp
    exact ⟨i,slot,off⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
