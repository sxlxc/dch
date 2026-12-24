module

public import DCH.Hull.ChartBucketRisePatchSeedLink
import Mathlib.Tactic

/-! Show that the newly allocated root occupies a separate region from all earlier rows. -/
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

open Patch (Plate sideArea Encased Face)
open NavigationRetirement (Owned)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flags_ : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Incremental.ResidentBase.Image} {reg : ℕ}

variable {s₀ : Sentinels.Symbolic.RecordKeys.Store ℕ} {node₁ node₂ : Item α}

variable {slice : Finset ℕ}


variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)


def Seeded (post : Config) (epoch : Epoch) (fb : Row) (z : Parent) (l k' : Side)
    (p : ℕ) (names : Names) (dst : Split.Log.Mem) (A : Finset ℕ) :=
  Seed fb post.tag names.first dst.heap A names.page (platform names z)
    (rootPair (pointers post epoch p) (branch post (z.1,l)) (branch post (epoch.tree.fresh+2,k')))

structure Shelter (c : Config) (h k : Rows 6) (fb : Row) (i : ℕ) (z y : Parent)
    (T : Layout) (mk : ℕ) : Prop where
  room : Room k fb c.tag (c.page i) T (namedStore c c.page 1 (Sentinels.Symbolic.pair i z y))
  here : marker k T.descriptor=some (.ptr mk)
  fresh : ∀j∈h.keys,j∉envelope T (c.page i) mk
  live : envelope T (c.page i) mk ⊆ k.keys

include all_

theorem shelter
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b)) :
    ∃mk,Shelter P v.heap (mask dst.heap frame.keys) fb epoch.tree.fresh (z.1,l) (epoch.tree.fresh+2,k')
      (platform names z) mk := by
  let T := platform names z
  have ln := all_.ln
  have earlier := ln.earlier
  have st := all_.st
  have held : Reserved P b' (mask dst.heap frame.keys) (P.page epoch.tree.fresh) T := by
    rw [ln.main.1]
    exact root_reserved ln.top _ (fun _ hi => ln.live (Finset.mem_union_left _ hi)) (by rw [ln.images])
  have clear (i) (mem : i∈names.first.keys) : i∉T.mask (P.page epoch.tree.fresh) := by
    rw [ln.main.1]
    exact apart ln.top _ _ mem
  have off_ : T.descriptor∉frame.keys := by
    intro bad
    exact clear _ (ln.live (Finset.mem_union_left _ bad)) (by simp [Layout.mask])
  have addr : pointers post epoch p (branch post (z.1,l))=P.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega),
      (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1]
  have addr' : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=P.page (epoch.tree.fresh+2) :=
    (Function.update_self ..).trans ln.sibling.1.symm
  have low : Patch.addressed (pointers post epoch p) (entry (branch post (z.1,l)))=key P P.page 1 (z.1,l) := by
    let y := branch post (z.1,l)
    change PageResidentMachine.item (pointers post epoch p y) y.2.dir=Carry.datum P (P.page z.1) 0 l
    rw [addr,←Carry.datum_eq P _ _ _ (treeNamed P.tag 0)]
    simp only [y,branch,tree,ln.tag]
    rfl
  have high : Patch.addressed (pointers post epoch p) (entry (branch post (epoch.tree.fresh+2,k')))=
      key P P.page 1 (epoch.tree.fresh+2,k') := by
    let y := branch post ((epoch.tree.fresh+2),k')
    change PageResidentMachine.item (pointers post epoch p y) y.2.dir=Carry.datum P (P.page (epoch.tree.fresh+2)) 0 k'
    rw [addr',←Carry.datum_eq P _ _ _ (treeNamed P.tag 0)]
    simp only [y,branch,tree,ln.tag]
    rfl
  have more : Kept (Arena.project (mask dst.heap (frame.keys∪images post b)))
      (Arena.project (F:=4) (mask dst.heap frame.keys)) := by
    rw [mask_project,mask_project]
    exact Patch.loosen _ Finset.subset_union_left
  have room : Room (mask dst.heap frame.keys) fb P.tag (P.page epoch.tree.fresh) T
      (namedStore P P.page 1 (Sentinels.Symbolic.pair epoch.tree.fresh (z.1,l) (epoch.tree.fresh+2,k'))) := by
    have ready := (show Seed _ _ _ _ _ _ _ _ from seed_).state.mono more
    rw [rootPair,low,high,←ln.main.1,←ln.tag] at ready
    exact ready
  have use := room
  obtain ⟨f,_,_,_,_,house_,_⟩ := room
  have mark : marker dst.heap T.descriptor=some (.ptr f.mark) := by
    have at_ := house_.mark
    rw [marker,lookup_mask _ off_] at at_
    exact at_
  refine ⟨f.mark,use,house_.mark,?_,?_⟩
  · intro i mem hit
    have seen := includes all_ mem
    rcases Finset.mem_insert.mp hit with rfl|hi
    · exact (show Seed _ _ _ _ _ _ _ _ from seed_).terminal _ mark seen
    exact clear i seen (List.mem_toFinset.mp hi)
  · exact Finset.insert_subset_iff.mpr ⟨marker_live held.physical house_.mark,
      fun _ hit => held.physical.live _ (List.mem_toFinset.mp hit)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
