module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterDesk
import Mathlib.Tactic

/-! Derive live owner slots and fresh sibling headers from the same arity branch that publishes the pair. -/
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


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}

structure Site (post : Config) (b : Fleet) (p : ℕ) (a : Layout) (slot : ResidentFleet.Slot) : Prop where
  member : p∈post.pages
  same : slot=b p
  private_ : Private post b p a
  head : a.header=(b p).header

theorem parent_site
    (data : Data c m own source fb epoch.tree.fresh height parent a)
    (panel : Backed c m fb own x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after h) :
    Site post b (c.page parent.1) a (m (c.page parent.1)) := by
  have member := desk.valid.joint.allocated _ ((start_.growth_.active _).mpr (Or.inr data.active))
  rw [start_.growth_.address _ data.active] at member
  obtain ⟨j,at_⟩ := panel.current.houses.face.page
  have ptr : Held (Arena.project own) (c.page parent.1) 0 (.ptr j) := by
    rw [←panel.current.page_]
    exact ⟨_,at_,rfl⟩
  have same := start_.old_slot _ member _ ptr
  refine ⟨member,same.symm,?_,by rw [same];exact data.stored.physical.header⟩
  intro i hi ne diff hit
  exact start_.apart _ hi (fun bad => data.stored.private_ _ bad ne diff hit)
    (data.stored.physical.live _ hit)

theorem Step.effects
    (desk : Desk post b epoch after u.heap)
    (site : Site post b p a slot)
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)
    (done : Step c fb u v p a slot A st site_ low high d de ls cell rs) :
    Desk post b epoch after v.heap ∧
      (2*degree c.exponent≤st.arity → ∃q hdr,v.reg 45=.ptr q ∧ Blank post b (mask v.heap A) q hdr ∧
        Preserves (a.kept p u.heap) (mask v.heap {q,hdr})) := by
  have eq := site.same
  subst slot
  rcases done.result with ⟨room,cell_,ol,nl,side,lo,hi,root,made,vis,_⟩ |
      ⟨full,sl,sr,cell_,q,e,hdr,ol,nl,or_,nr,made,_,_⟩
  · obtain ⟨r,_,_,_,handle,_⟩ := vis
    have change_ : Exchange post b epoch.db u.heap v.heap p a :=
      ⟨desk.valid.joint,desk.public_,site.member,site.private_,site.head,made.kept,
        base_of_resident made.published.resident,made.higher_,r,handle⟩
    exact ⟨desk.exchange change_,fun full => (Nat.not_lt.mpr full room).elim⟩
  obtain ⟨change_,blank,rest⟩ := exchange_twins desk.valid.joint desk.public_ site.member
    site.private_ site.head (live_mask ok.free live) made.twins made.higher_
  exact ⟨desk.exchange change_,fun _ => ⟨q,hdr,made.right_,blank,rest⟩⟩

theorem vacant_tail
    (save : Preserves (a.kept p h) (mask k {i,hd}))
    (inside : (a.mask p).toFinset⊆remaining) (less : above⊆remaining) :
    Preserves (visible h trash remaining) (mask (visible k trash above) {i,hd}) := by
  rw [visible,visible,mask_union,Finset.union_comm _ ({i,hd} : Finset ℕ),←mask_union]
  intro j row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  unfold protect at off ⊢
  rw [lookup_mask _ (fun hit => off (Finset.union_subset_union (Finset.Subset.refl _) less hit))]
  exact save _ _ ((a.outside _ _ (fun hit =>
    off (Finset.mem_union_right _ (inside (List.mem_toFinset.mpr hit))))).trans rd)


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
