module

public import DCH.Hull.ChartBucketRisePatchRecoverFit
import Mathlib.Tactic

/-! Restore the repacked bottom page in the caller's heap, including ownership, all sibling bounds and the private secondary representation. -/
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

variable (st_ : Loaded c post epoch fb x z o a r u b source q frame)
    (record_ : FitPage c post b epoch fb x z o a r' u v A l j ord nav side left_ right_ root)
    (later : Preserves (mask v.heap B) k)
    (inside : B∪images post b⊆A)

include st_ record_ in
theorem fit_table :
    Table post v.heap source fb (z.1,l) (Flat.updated a r' epoch j ord nav) := by
  have built := record_.one.made
  obtain ⟨rows,nd⟩ := record_.map_ j
  have len := rows.length_eq.trans record_.prepared.length
  rw [←packed st_.g.tag record_.one.pack record_.prepared.length] at rows
  exact built.table st_.g.tag (st_.g.address _ st_.active) record_.one.size (move rows (mask_keep _ _))
    len nd st_.payload

include st_ record_ later inside in
theorem fit_alignment :
    let next := Flat.updated a r' epoch j ord nav
    Aligned post (masked next (post.page z.1) k (images post b)) fb (z.1,l) next := by
  obtain ⟨rows,_⟩ := record_.map_ j
  rw [←packed st_.g.tag record_.one.pack record_.prepared.length] at rows
  have saved_ := NavigationSpliceRepack.hide record_.one.made.keep A.toList
  rw [st_.g.address _ st_.active]
  exact move (move rows saved_) (mask_store later inside _ _)

include st_ record_ later inside in
theorem fit_storage
    (final_ : Flight post b epoch.db u.heap k (c.page z.1)) :
    Reserved post b k (post.page z.1) (Flat.updated a r' epoch j ord nav) := by
  let p := c.page z.1
  let next := Flat.updated a r' epoch j ord nav
  have made := record_.one.made
  have before_ := st_.reserved
  have phys : Storage v.heap p (b p) next :=
    ⟨made.resident,made.spine,made.head,before_.physical.header⟩
  have member : p∈post.pages := by
    unfold p;rw [←st_.g.address _ st_.active]
    exact st_.old.index.joint.allocated _ ((st_.g.active _).mpr (Or.inr st_.active))
  have sub : B⊆A := Finset.subset_union_left.trans inside
  have clean_ : B⊆(next.kept p v.heap).keys :=
    sub.trans (record_.guard_.safe.trans (Payload.kept made.keep))
  have local_ (i) (hit : i∈next.mask p) : k.lookup i=v.heap.lookup i := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (phys.live _ hit)
    exact (later _ _ ((lookup_mask _ (fun bad => off (clean_ bad) hit)).trans rd)).trans rd.symm
  rw [st_.g.address _ st_.active]
  refine ⟨phys.transport local_ ?_ ?_,(external made before_.private_ st_.old.index.joint).1,?_⟩
  · intro i hi
    have mem : i∈images post b := Finset.mem_biUnion.mpr ⟨_,member,hi⟩
    have free := images_off st_.old.index.joint mem member
    have same_ := (external made before_.private_ st_.old.index.joint).2 i (images_inside _ _ mem)
      free.1 (fun eq => free.2 (eq.trans before_.physical.header))
    exact (final_.image _ mem).trans same_.symm
  · intro i hit row rd
    have saved_ := record_.guard_.tip _ (record_.one.mark.symm.trans hit)
    apply NavigationSpliceRepack.projected later
    rw [mask_project,lookup_mask _ (fun bad => saved_ (sub bad))]
    exact rd
  · intro i hit
    change marker k a.descriptor=some (.ptr i) at hit
    rw [Shield.marker,local_ a.descriptor (by simp [Layout.mask,next,Flat.updated])] at hit
    exact fun bad => record_.guard_.tip _ (record_.one.mark.symm.trans hit)
      (inside (Finset.mem_union_right _ bad))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
