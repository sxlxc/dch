module

public import DCH.Hull.ChartBucketRisePatchFitCommit
import Mathlib.Tactic

/-! Recover the effect of the actual leaf registration on every earlier page and its secondary ownership. -/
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

variable {r' : Splice} {B : Finset ℕ}

structure Expanded (c post : Config) (m b : Fleet) (own k : Rows 6) (n : ℕ) (db : DB) : Prop where
  growth_ : Growth c post (n+1)
  image : images post b⊆images c m
  inventory : ∀i∈post.pages,b i=m i ∨ (b i).image=emptyImage
  private_ : ∀i∈post.area b,i∉c.area m → i∉own.keys
  joint : Joint post.registry post.extra post.pages post.page post.point k db.links b

theorem Begun.expanded
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (final_ : Flight post b epoch.db u.heap k p) :
    Expanded c post m b own k epoch.tree.fresh epoch.db := by
  obtain ⟨_,allocated⟩ := start_.enrolled
  obtain ⟨_,_,leaf,_,_⟩ := allocated.fresh
  refine ⟨start_.stage.g,start_.image_le,?_,start_.new_areas eq,final_.joint⟩
  intro i hi
  rcases leaf.inventory _ hi with old|new_
  · exact Or.inl old.2
  · exact Or.inr new_.1

theorem Expanded.reserved
    (ext : Expanded c post m b own k n db)
    (old : Reserved c m own (c.page i) a)
    (now : Reserved c m k (c.page i) a)
    (active : c.active i) :
    Reserved post b k (post.page i) a := by
  have mem := ext.joint.allocated _ ((ext.growth_.active i).mpr (Or.inr active))
  rw [ext.growth_.address _ active] at mem ⊢
  refine ⟨?_,?_,fun j hit inside => now.tip _ hit (ext.image inside)⟩
  · rcases ext.inventory _ mem with same|empty_
    · rw [same];exact now.physical
    exact changeSlot now.physical (ext.joint.fleet.slots _ mem) empty_
  · intro j hj ne diff hit
    exact ext.private_ _ hj (fun bad => old.private_ _ bad ne diff hit) (old.physical.live _ hit)

theorem names_active {pg : Sentinels.Symbolic.Page (Tier (height+1))}
    (young : Well (height+1) (fun z => z.1<first ∧ c.active z.1) pg)
    (agree : ∀i,i<first → c.active i → page i=c.page i) :
    Page.named c.tag (location page (height+1)) pg=Page.named c.tag (location c.page (height+1)) pg := by
  induction young with
  | @tip t ok =>
    change Page.tip (key c page (height+1) t)=Page.tip (key c c.page (height+1) t)
    obtain ⟨j,st⟩ := t
    rw [Carry.key_node,Carry.key_node,agree _ ok.1 ok.2]
  | link _ _ il ir => simp only [Sentinels.Symbolic.Page.link,Page.named,il,ir]

theorem Expanded.same
    (ext : Expanded c post m b own k n db)
    (data : Data c m k source fb n height parent a) :
    namedStore post post.page (height+1) parent=namedStore c c.page (height+1) parent := by
  simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,ext.growth_.tag]
  rw [names_active data.young (fun i _ hi => ext.growth_.address _ hi)]

theorem Expanded.edge {cell : Cell}
    (ext : Expanded c post m b own k n db)
    (old : Edge c m k fb p a cell elem) :
    Edge post b k fb p a cell elem := by
  obtain ⟨ptr_,tip,i,active,where_⟩ := old
  have keep : Preserves (masked a p k (images c m)) (masked a p k (images post b)) :=
    mask_subset ext.image _
  refine ⟨ptr_,?_,i,(ext.growth_.active i).mpr (Or.inr active),where_.trans (ext.growth_.address _ active).symm⟩
  rw [ext.growth_.tag]
  exact tip.mono (NavigationSpliceRepack.projected keep)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
