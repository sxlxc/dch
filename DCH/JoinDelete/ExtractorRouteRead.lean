module

public import DCH.JoinDelete.ExtractorRouteAttach
import Mathlib.Tactic

/-! Both attachment passes preserve the leaf and the published handles in field three. -/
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

variable {m : Mem}
local notation "attached_" => Attached D h x y n l r S U A B slots m

theorem Attached.preserve (act : attached_) (i : ℕ) :
    FingerTree.Code.read m.heap i 3=FingerTree.Code.read n.heap i 3 := by
  obtain ⟨k,fr,_,post⟩ := act.changed
  exact (post.fields _ _ (by decide) (by decide) (by decide)).trans
    (fr.fields _ _ (by decide) (by decide) (by decide))

theorem Attached.owner (act : attached_) (hi : i∈h.keys) :
    FingerTree.Code.read m.heap i 2=FingerTree.Code.read n.heap i 2 := by
  obtain ⟨k,fr,_,post⟩ := act.changed
  refine (post.owner i ?_).trans (fr.owner i ?_)
  · rintro mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact (act.setup.newB _ hq).2.2 hi
  · rintro mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact (act.setup.newA _ hq).2.2 hi

theorem Attached.leaf (act : attached_)
    (leaf : Paper.Refresh.Promote.Leaf D h i xs) :
    Paper.Refresh.Promote.Leaf D m.heap i xs := by
  obtain ⟨k,fr,_,post⟩ := act.changed
  have ext := act.setup.old
  refine ⟨post.thread (fr.thread (leaf.thread.extend ext)),?_,leaf.points,leaf.bases,?_⟩
  · exact (act.owner (SharedHandle.Retained.read_live leaf.count)).trans
      (SourceSplice.Extends.read ext leaf.count)
  · intro q hq
    exact (post.fields _ _ (by decide) (by decide) (by decide)).trans
      ((fr.fields _ _ (by decide) (by decide) (by decide)).trans
        (SourceSplice.Extends.read ext (leaf.index _ hq)))

theorem Attached.links (act : attached_) (mem : p∈S) (hit : p∈UpperChain (S∪U)) :
    ∃i j, Selected h (x.movedTo m.heap) (y.movedTo m.heap) p i j ∧
      FingerTree.Code.read m.heap (D.base p) 5=some (.ptr j) ∧
      FingerTree.Code.read m.heap j 5=some (.ptr i) := by
  have low : p∈UpperChain S := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left mem (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  rw [←act.setup.left.points] at low
  rw [←act.setup.right.points] at hit
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp low
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp hit
  have stack := (act.published b hb).stack
  rw [act.setup.right.handles b hb,eb,←ea,added_at act.setup.left ha,ea] at stack
  obtain ⟨first,_,off⟩ := act.setup.newA _ ha
  obtain ⟨second,held,away⟩ := act.setup.newB _ hb
  rw [ea] at first
  rw [eb] at second
  refine ⟨a.addr,b.addr,⟨⟨first.external,?_⟩,⟨second.external,?_⟩,held,off,away⟩,
    stack.down.1,stack.down.2.1⟩
  · apply (act.preserve _).trans
    rw [←act.setup.heap];exact first.field
  · apply (act.preserve _).trans
    rw [←act.setup.heap,act.setup.opened.pair.same];exact second.field

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
