module

public import DCH.Hull.ChartBucketRisePatchCascadePublishNames
import Mathlib.Tactic

/-! Transfer the addressed-tree validity invariant to the named staged update. -/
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


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

open BTree Perturb Filter
structure Alive (epoch out : Epoch) : Prop where
  old : ∀i∈epoch.tree.root.nodes,i∈out.tree.root.nodes
  terminal : epoch.tree.fresh+1∈out.tree.root.nodes
  limit : ∀i∈out.tree.root.nodes,i<out.tree.fresh
  unique : out.tree.root.nodes.Nodup

theorem alive
    (root_ : epoch.tree.root=.live (height+1) nodeX)
    (miss : order c x (height+1) nodeX≠.eq)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch) :
    Alive epoch (Split.staged c epoch x) := by
  let out := Split.staged c epoch x
  let g := degree c.exponent
  obtain ⟨η,⟨p⟩,equal⟩ := (logical.and (Sentinels.Symbolic.put_real c.tag g x epoch.tree).2).exists
  let v := p.state
  let t := epoch.tree.real c.tag η
  let z := out.tree.real c.tag η
  let x₀ := x.value c.tag η
  have keys : epoch.tree.real c.tag η=v.shadow.endpoints := congrArg (fun z => z.endpoints) v.state
  have fields : epoch.tree.table c.tag η=v.shadow.extents := congrArg (fun z => z.extents) v.state
  rw [keys,fields] at equal
  have enough : 2≤g := (epoch_parameters large).1
  have edit := Addressed.putExtent_ok enough x₀ v.shadow.endpoints v.sound.tree v.shadow.extents v.sound.fields
  have result : (Addressed.add g x₀ t).ret.1=z := by
    have eq := congrArg (fun z => z.ret.1) equal
    rw [edit.1] at eq
    unfold t
    rw [keys]
    exact congrArg Prod.fst eq
  have valid : t.Valid g := by unfold t;rw [keys];exact v.sound.tree
  have ok := Addressed.add_valid enough x₀ t valid
  dsimp only at ok
  rw [result] at ok
  have lo : t.root.labels=epoch.tree.root.nodes := Sentinels.Symbolic.Root.nodes_real c.tag η _
  have hi : z.root.labels=out.tree.root.nodes := Sentinels.Symbolic.Root.nodes_real c.tag η _
  have next : epoch.tree.fresh+1<out.tree.fresh := by
    simp only [out,Split.staged,Split.changed,Sentinels.Symbolic.put,root_]
    exact bump miss _ _
  have new_ := allocated enough x₀ t valid (epoch.tree.fresh+1) (Nat.lt_succ_self _)
    (by rw [result];exact next)
  rw [result,hi] at new_
  change Alive epoch out
  exact ⟨fun i h => hi ▸ ok.2 i (lo.symm ▸ h),new_,fun i h => ok.1.2.2 i (hi.symm ▸ h),
    hi ▸ ok.1.2.1⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
