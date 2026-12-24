module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterCut
import Mathlib.Tactic

/-! The split path emits a registerable page for each physical separator in the raw log. -/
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
theorem start_registered
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (plan : Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame))
    (made : BottomCut c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l k' p d)

    (clear : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) (remaining∪images c m))
    (safe : let z := bottom c x height nodeX
      (mask mid.heap own.keys).keys∪(remaining∪images c m)⊆
        ((layout_ z.1).kept (c.page z.1) u.heap).keys)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (live : (mask mid.heap own.keys).keys∪(remaining∪images c m)⊆v.heap.keys)
    (positive : 0<degree c.exponent) :
    ∃dst time paid trash,start.Runs v dst time (v.size+time) ∧
      time≤60000*paid+60 ∧ trash.length=Seek.count c x (height+1) nodeX ∧
      trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys) ∧
      AnchorLive dst trash (fresh before.heap) ∧
      Origin c post m b own epoch ∧ Desk post b epoch u.heap dst.heap ∧
      Preserves frame dst.heap ∧ Disjoint (trash.toFinset∪surround before frame) (post.area b) ∧
      ReadyEnd c post m b own source fb layout_ x epoch.tree.fresh (surround before frame) trash height nodeX dst paid := by
  let z := bottom c x height nodeX
  let upper := remaining∪excluded c m (surround before frame)
  let first_ := epoch.tree.fresh
  obtain ⟨next,rest,trash,path,anchor,count,same,keep,alive,offer,pins⟩ :=
    first_split start_ state eq degree_ made live
  have road := plan.path _ _ path
  have dec : order c x 1 z=order c x (height+1) nodeX := by
    rw [order_aim c x 1,order_aim c x (height+1),start_.returned.focus];rfl
  have symbolic := made.symbolic dec start_.entered.lessOrGreater next
  have events : (growth c x first_ next 1 z).events=topEvent next 0 (z.1,l) (first_+2,k')::[] := by
    rw [symbolic];rfl
  have fresh_ : Carry.Fresh first_ 1 (growth c x first_ next 1 z) := by
    have hi : z.1<first_ := state.limit _ start_.writable.active
    have le : next≤first_ := road.ceiling
    rw [symbolic]
    refine ⟨show first_<first_+3 by omega,?_⟩
    intro ev mem j hit
    obtain rfl := List.mem_singleton.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    change j<first_+3
    change j=z.1 ∨ j=first_+2 ∨ j=next at hit
    omega
  obtain ⟨s,go,appended,ready,wires,raw⟩ := capture offer pins alive events
    ((made.fixed_.saved 57 (by decide)).trans start_.returned.log)
  have waiting : Waiting c fb x first_ next 0 z upper trash rest s :=
    ⟨fresh_,_,_,_,_,_,ready,wires,raw⟩
  obtain ⟨flag,pending⟩ := waiting.flag
  have kept := masked_keep appended.available (Finset.Subset.refl trash.toFinset)
  have current := appended.anchor anchor
  obtain ⟨st_,desk,apart,sup,hd,blank⟩ := cut_desk start_ state eq made clear safe old stable same
  have inside : bottomRange c layout_ z ∪ remaining ⊆ own.keys :=
    Finset.union_subset (fun _ hit => start_.writable.reserved.physical.live _ (List.mem_toFinset.mp hit))
      (plan.apart.live.trans (Payload.kept ((layout_ z.1).subset _ _)))
  have queued : Pending post b source (visible s.heap trash upper) fb c.tag (s.reg 57)
      (growth c x first_ next 1 z).events := by
    have avail := masked_keep appended.available (Finset.Subset.refl (protect trash upper))
    refine ⟨?_,fun _ _ rd => avail _ _ (sup _ _ rd),_,_,raw,?_⟩
    · rw [events]
      change Unused post [first_+2]
      refine ⟨by simp,?_⟩
      intro j mem
      obtain rfl := List.mem_singleton.mp mem
      exact st_.unused (Nat.lt_succ_self _)
    rw [events]
    apply Vacancies.add (hd:=hd) _ .nil
    change Blank post b _ (Function.update c.page (first_+2) p (first_+2)) _
    rw [Function.update_self]
    exact blank.relocate (masked_keep avail (Finset.Subset.refl _)) (fun _ _ hit => hit)
  have held : Preserves frame s.heap := fun _ _ rd => appended.available _ _
    (made.fixed_.outside _ _ (start_.stage.frame_.kept _ _ (start_.external _ _ rd)))
  obtain ⟨dst,time,paid,run,charge,out,stored,last,halt⟩ := loop_registered (u:=flaggedPair s) st_ road
    (fun _ _ rd => kept _ _ (keep _ _ rd)) ⟨current.cursor,current.held⟩
    (Finset.mem_insert_self ..) positive (alive.trans (Payload.kept appended.available))
    (fun _ hit => Finset.mem_insert_of_mem hit) held inside (desk.keep appended.available) queued
    (Or.inr ⟨pending,ready.first_⟩)
  have all_ := Routine.seq_runs 62 go (Routine.seq_runs 62 flag run)
  have sz : (flaggedPair s).size=v.size+2 := appended.size
  have ss := appended.size
  exact ⟨dst,_,paid,trash,all_.mono le_rfl (by omega),by omega,count,same,out,st_,last,stored,apart,halt⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
