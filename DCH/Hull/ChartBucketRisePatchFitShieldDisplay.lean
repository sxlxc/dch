module

public import DCH.Hull.ChartBucketRisePatchFitShield
import Mathlib.Tactic

/-! The edited bottom remains readable without any other internal page. Use the same projected endpoint records for its directory and bounds. -/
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

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem fit_shown
    (st_ : Loaded c post epoch fb x z o a r u b source q frame)
    (record_ : FitPage c post b epoch fb x z o a r' u v A l j ord nav side left_ right_ root)
    (later : Preserves (mask v.heap B) k)
    (inside : B∪images post b⊆A)
    (linked : LinkedHead post (mask k (images post b)) z.1)
    (head : Held (Arena.project (mask k (images post b))) (post.page z.1) 1
      (.ptr (b (post.page z.1)).header))
    (free : (b (post.page z.1)).header∉images post b) :
    ∃w,Display post b (mask k (images post b)) fb 1 (z.1,l) w := by
  let next := Flat.updated a r' epoch j ord nav
  have addr := st_.g.address _ st_.active
  obtain ⟨active,row,rd,back⟩ := linked
  have align := fit_alignment st_ record_ later inside
  obtain ⟨root,side,lo,hi,⟨w,hit,ptr⟩,⟨hdr,link,edge⟩,raw,nav⟩ := record_.one.visible
  have pageRead : k.lookup (c.page z.1)=v.heap.lookup (c.page z.1) :=
    fit_preserved record_ later inside List.mem_cons_self
  have headRead : k.lookup a.header=v.heap.lookup a.header :=
    fit_preserved record_ later inside (by simp [Flat.updated,Layout.mask])
  have read := mask_keep _ _ _ _ rd
  rw [addr,pageRead] at read
  obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data read))
  have pass := NavigationSpliceRepack.projected (mask_both later inside)
  rw [mask_project v.heap] at pass
  have same : store post (z.1,l)=namedSide c l := by
    change namedSide post l=_
    simp only [namedSide,st_.g.tag]
  refine ⟨.ptr side,display_root (f:=flags a r' epoch) (left_:=lo) (right_:=hi) ?_ active head⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [same]
    exact ⟨row,root,rd,ptr,back,raw.mono pass⟩
  · rw [same]
    exact nav.mono pass
  · change Held _ (b (post.page z.1)).header _ _
    refine ⟨hdr,?_,edge⟩
    rw [mask_project,lookup_mask _ free,addr,←st_.reserved.physical.header,
      Arena.project_lookup,headRead,←Arena.project_lookup]
    exact link
  · intro e he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned align he
    have eq : flags a r' epoch (PairPage.item post y).data=next.slot y.1 := by
      change Up.slots a.slot (epoch.tree.fresh+1) r'.loc (PairPage.name post y)=_
      by_cases h : y.1=epoch.tree.fresh+1 <;>
        simp [Up.slots,next,Flat.updated,PairPage.name,treeNamed,h]
    rw [eq]
    exact ⟨y,rfl,seat.mono (smaller _ _ _ _)⟩

theorem result_root
    (grow_ : Growth c post i)
    (active : c.active z.1)
    (bound : Bounds id (Carry.slot (region h A)) fb c.tag (region h A) (key c c.page 1 (z.1,l)))
    (saved : Preserves (mask h A) k) :
    ReadyRoot post k fb 0 (z.1,l) := by
  have pass := NavigationSpliceRepack.projected saved
  rw [mask_project] at pass
  unfold ReadyRoot
  rw [Carry.key_node,grow_.address _ active,Carry.datum,grow_.tag]
  exact Carry.to_slot (bound.mono pass)

theorem shield_after
    (keep : Preserves (mask h (remaining∪B)) k)
    (sub : remaining⊆A) :
    Preserves (mask h (A∪B)) (mask k A) := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  have smaller : remaining∪B⊆A∪B := Finset.union_subset_union sub (Finset.Subset.refl _)
  rw [lookup_mask _ (fun hit => off (Finset.mem_union_left _ hit))]
  exact keep _ _ ((lookup_mask _ (fun hit => off (smaller hit))).trans rd)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
