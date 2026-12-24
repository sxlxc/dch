module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterCrown
import Mathlib.Tactic

/-! A propagated split places a fresh root before registering the siblings. -/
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
theorem close_double
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (held : Preserves frame u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (old : Archive c own m epoch (frozen c m own) fb)
    (queued : Pending post b source (visible u.heap trash (∅∪excluded c m (surround before frame))) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).events)
    (live : protect trash (∅∪excluded c m (surround before frame))⊆u.heap.keys)
    (anchor : AnchorLive u trash (fresh before.heap))
    (pair : Unresolved c fb x epoch.tree.fresh epoch.tree.fresh height nodeX
      (∅∪excluded c m (surround before frame)) trash [] u) :
    ∃dst,raiseRoot.Runs u dst (4*trash.length+41076) (u.size+60) ∧
      ∃page,Enterable c post m b epoch fb x height nodeX dst frame source after page (dst.reg 45) true := by
  obtain ⟨⟨fresh_,l,r,pg,ld,rd,offer,pins,log⟩,_,_⟩ := pair
  obtain ⟨v,go,tidy⟩ := drain_runs offer.pending anchor
  have available := retained old eq same live tidy
  have pass := after_sweep (remaining:=∅) (c:=c) (m:=m) (before:=before) (frame:=frame)
    (by rw [Finset.empty_union];exact tidy.surround before frame)
    (u:=u) (trash:=trash) (dst:=v)
  have widen := NavigationSpliceRepack.projected pass
  rw [visible_project,mask_project] at widen
  have left := Carry.to_slot (offer.low.mono widen)
  have right := Carry.to_slot (offer.high.mono widen)
  obtain ⟨dst,p,d,hd,cs,ord,nav,run,built⟩ := crown_runs left right available
    ((tidy.reg 47 (by decide) (by decide)).trans offer.left_)
    ((tidy.reg 45 (by decide) (by decide)).trans offer.right_)
  have body := Routine.seq_runs 62 go run
  have size := tidy.count
  let page := Function.update pg epoch.tree.fresh p
  have agree : Agree c epoch.tree.fresh page :=
    fun i hi => (Function.update_of_ne hi.ne _ _).trans (offer.agree _ hi)
  obtain ⟨less,more,_⟩ := root_names state offer.growth_
  have lo : key c page (height+1) l=key c pg (height+1) l := by
    obtain ⟨a,b⟩ := l
    rw [Carry.key_node,Carry.key_node,show page a=pg a from Function.update_of_ne less.ne _ _]
  have hi : key c page (height+1) r=key c pg (height+1) r := by
    obtain ⟨a,b⟩ := r
    rw [Carry.key_node,Carry.key_node,show page a=pg a from Function.update_of_ne more.ne' _ _]
  have motion : Tracks post b (clean u.heap trash) (clean u.heap trash) := Tracks.same (fun _ _ => rfl)
  have current : Desk post b epoch after v.heap :=
    (desk.track (Tracks.close motion (Finset.Subset.refl _) apart tidy)).keep (mask_keep _ _)
  have frame_ : Preserves frame (frozen post b v.heap) :=
    swept_frame eq same held apart (Finset.disjoint_empty_left (s:=frame.keys))
      (by rw [tidy.heap];exact ⟨rfl,rfl,fun _ _ => rfl⟩)
  have frameDst := masked_keep built.built.keep (Finset.Subset.refl (post.area b))
  have raw := bind_root state offer.growth_ (log.mono pass) p
  have pending := queued.move pass
  have confirmed := pending.slots_ raw
  rw [mask_union] at confirmed
  have inside := (Payload.kept pending.2.1).trans (Payload.kept (mask_keep _ _))
  obtain ⟨blank,slots⟩ := built.registration (Finset.union_subset available inside) current confirmed
  rw [←mask_union] at blank
  have support : Preserves source (mask dst.heap (frame.keys∪images c m)) :=
    fun _ _ rd => masked_keep built.built.keep (Finset.Subset.refl _) _ _ (pending.2.1 _ _ rd)
  have head_ : page epoch.tree.fresh=p := Function.update_self ..
  refine ⟨dst,body.mono (by omega) (by omega),page,current.keep built.built.keep,
    fun _ _ rd => frameDst _ _ (frame_ _ _ rd),support,⟨agree,fresh_,?_⟩,
    ⟨l,r,v,d,hd,cs,ord,nav,offer.growth_,?_⟩,unused_root state st_ offer.growth_ queued.1,?_⟩
  · rw [built.ptr,built.saved 57 (by decide),tidy.reg 57 (by decide) (by decide)]
    exact raw.mono (masked_keep built.built.keep (Finset.Subset.refl _))
  · rw [lo,hi,head_]
    exact built
  · apply Vacancies.add (hd:=hd)
    · rw [head_];exact blank
    · rw [head_,mask_union (A:=frame.keys∪images c m)];exact slots

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
