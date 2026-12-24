module

public import DCH.Hull.ChartBucketRiseCrown
public import DCH.Hull.ChartBucketFitCheck
import Mathlib.Tactic

/-! Every symbolic child has a live seat in the physical complement.
Its identifier differs from the parent and is strictly below the
next free identifier. Verify both halves of the symbolic split. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


open Sentinels.Symbolic (powers)

theorem with_members {ok pred : Child → Prop} {dir : Sentinels.Symbolic.Page Child}
    (well : Well 0 ok dir)
    (lift : ∀y,ok y → Sentinels.Symbolic.entry 0 y∈dir.items → pred y) : Well 0 pred dir := by
  induction well with
  | tip v => exact .tip (lift _ v List.mem_cons_self)
  | link _ _ l r =>
    exact .link (l (fun y hy mem => lift y hy (List.mem_append_left _ mem)))
      (r (fun y hy mem => lift y hy (List.mem_append_right _ mem)))

theorem live_cells (tab : Table c h source fb z a) (valid : Cached epoch.tree.extents 1 z)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) :
    Well 0 (fun y => Cached epoch.tree.extents 0 y ∧ y.1≠z.1 ∧ y.1<epoch.tree.fresh) z.2.dir := by
  rw [Cached] at valid
  apply with_members valid.2
  intro y prior mem
  have present : PairPage.item c y ∈ PageCollectMachine.items (store c z).dir := by
    change _∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) z.2.dir)
    rw [items_named]
    exact List.mem_map_of_mem mem
  obtain ⟨_,_,child,eq,seat,_⟩ := aligned tab.alignment present
  have name : y.1=child.1 := congrArg (fun e => e.data.1) eq
  refine ⟨prior,?_,by rw [name];exact finite _ seat.live⟩
  obtain ⟨_,rd,_⟩ := seat.page
  have away := off (Finmap.mem_of_lookup_eq_some rd)
  intro same
  rw [←name,same] at away
  exact away List.mem_cons_self

theorem check (tab : Table c h source fb z a) (valid : Cached epoch.tree.extents 1 z)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) : Checked c epoch z := by
  have cells_ := live_cells tab valid finite
  rw [Cached] at valid
  exact ⟨valid.1,cells_.weaken (fun _ v => ⟨v.1,v.2.1,v.2.2.le⟩),finite⟩

theorem cut {ok : Child→Prop} (valid : Well 0 ok z.2.dir)
    (low : ok (one epoch c x z o)) (high : ok (two epoch c x z o))
    (full : 2*degree c.exponent≤z.2.arity) (result : fixed c epoch x z o=.two l k') :
    Well 0 ok l.dir ∧ Well 0 ok k'.dir := by
  have closed := valid.closed (powers c.tag) x [] (fun _ proof => proof) (.link (.tip low) (.tip high))
  have packed := closed.collect [] (by simp)
  simp only [fixed,Sentinels.Symbolic.Store.repair,Nat.not_lt.mpr full,↓reduceIte,
    BTree.Growth.two.injEq] at result
  obtain ⟨rfl,rfl⟩ := result
  constructor
  · apply Well.collapse (Well.tip low)
    intro p hp
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hp
    exact packed _ (List.mem_of_mem_take mem)
  · apply Well.collapse (Well.tip high)
    intro p hp
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hp
    exact packed _ (List.mem_of_mem_drop mem)

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
