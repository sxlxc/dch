module

public import DCH.Hull.ChartBucketRisePatchFitShieldDisplay
import Mathlib.Tactic

/-! Establish the reusable local storage invariant for the newly packed bottom, with no access to unrelated internal pages. -/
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

theorem writable_under
    (was : Writable c m h source fb z a)
    (stored : Reserved c m k (c.page z.1) a)
    (align : Aligned c (masked a (c.page z.1) k (images c m)) fb z a)
    (payload : Preserves source k) :
    Writable c m k source fb z a := by
  have tab := was.table
  have phys := stored.physical
  exact ⟨was.active,stored,⟨⟨_,_,phys.contents⟩,phys.spine,phys.head,tab.distinct,tab.measured,tab.ordinary,
    tab.history,phys.live,fun _ _ rd => (a.outside _ _ (off (Finmap.mem_of_lookup_eq_some (tab.keys _ _ rd)))).trans
      (payload _ _ rd),tab.canonical,move align (mask_keep _ _)⟩,align⟩

theorem LocalBottom.of_fit {E : Finset ℕ}
    (st_ : Loaded c post epoch fb x z o a r u b source q frame)
    (record_ : FitPage c post b epoch fb x z o a r' u v A l j ord nav side left_ right_ root)
    (bound : Bounds id (Carry.slot (region v.heap A)) fb c.tag (region v.heap A) (key c c.page 1 (z.1,l)))
    (later : Preserves (mask v.heap B) k)
    (inside : (B∪E)∪images post b⊆A)
    (outside : Disjoint E (images post b))
    (payload : Preserves source (mask k E))
    (final_ : Flight post b epoch.db u.heap k (c.page z.1))
    (linked : LinkedHead post u.heap z.1) :
    let a' := Flat.updated a r' epoch j ord nav
    LocalBottom post b (mask k E) source fb (z.1,l) a' := by
  let a' := Flat.updated a r' epoch j ord nav
  have small : B∪images post b⊆A := (Finset.union_subset_union
    Finset.subset_union_left (Finset.Subset.refl _)).trans inside
  have sub : E⊆A := (Finset.subset_union_right.trans Finset.subset_union_left).trans inside
  have sec : Preserves (mask v.heap (B∪E)) (mask k E) := by
    rw [←mask_union];exact hide later _
  have pass := mask_both sec inside
  have old := fit_writable st_ record_ later small final_
    (fun _ _ rd => mask_keep _ _ _ _ (payload _ _ rd))
  have addr := st_.g.address _ st_.active
  have place : E⊆(a'.kept (c.page z.1) v.heap).keys :=
    sub.trans (record_.guard_.safe.trans (Payload.kept record_.one.made.keep))
  have dis (i) (hi : i∈a'.mask (post.page z.1)) : i∉E := by
    rw [addr] at hi
    exact fun bad => off (place bad) hi
  have joint := final_.joint
  have member := joint.allocated _ linked.1
  have stored : Reserved post b (mask k E) (post.page z.1) a' := by
    have was := old.reserved
    have desc := dis _ (show a'.descriptor∈a'.mask (post.page z.1) by simp [Layout.mask])
    refine ⟨was.physical.restrict dis ?_ ?_,was.private_,?_⟩
    · intro i hi
      exact Finset.disjoint_right.mp outside (Finset.mem_biUnion.mpr ⟨_,member,hi⟩)
    · intro i hit bad
      change marker k a.descriptor=some (.ptr i) at hit
      rw [Shield.marker,fit_preserved record_ later small (by simp [Layout.mask,Flat.updated])] at hit
      exact record_.guard_.tip i (record_.one.mark.symm.trans hit) (sub bad)
    · intro i hi
      rw [Shield.marker,lookup_mask _ desc] at hi
      exact was.tip _ hi
  have page_ := dis (post.page z.1) List.mem_cons_self
  have active := linked.1
  obtain ⟨_,rd,back⟩ := (final_.linked linked).2
  have free : post.page z.1∉images post b := fun bad => (images_off joint bad member).1 rfl
  have rd' := (lookup_mask (mask k E) free).trans ((lookup_mask k page_).trans rd)
  have ready := fit_shown st_ record_ sec inside ⟨active,_,rd',back⟩
    ⟨_,LeafPage.data rd',fleet_headers (c:=post) joint (fun _ _ hit => hit) _ active _ rd⟩
    (fun bad => (images_off joint bad member).2 rfl)
  exact ⟨writable_under old stored (fit_alignment (z:=z) st_ record_ sec inside) payload,ready,
    result_root st_.g st_.active bound pass⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
