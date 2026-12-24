module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterClose
import Mathlib.Tactic

/-! A path stopping at a non-full node has no unregistered root. -/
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
def saveParent : Split.Log.Code := assign (.copy 45 58)
def remember (u : Split.Log.Mem) := u.put 58 (u.reg 45)

theorem saveParent_runs (u : Split.Log.Mem) :
    (saveParent.code 62).Runs u (remember u) 1 u.size :=
  (saveParent.sound 62 (s:=u) rfl).1

theorem close_single
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (held : Preserves frame u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (dis : own.Disjoint frame)
    (inside : changed_∪remaining⊆own.keys)
    (queued : Pending post b source (visible u.heap trash (remaining∪excluded c m (surround before frame))) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh j (n₀+1) origin).events)
    (stock : Stock c m fb (clean u.heap trash) layout_ x epoch.tree.fresh (surround before frame) n₀ origin j changed_ remaining stack height nodeX final_)
    (closed : Settling c fb x epoch.tree.fresh j n₀ origin (remaining∪excluded c m (surround before frame)) trash stack u)
    (anchor : AnchorLive u trash (fresh before.heap))
    (live : LivePages c)
    (outside : ∀i,c.active i → c.page i∉surround before frame)
    (early : nodeX.1<epoch.tree.fresh) :
    ∃dst time,finish.Runs (remember u) dst time u.size ∧ time+60000*Carry.cost c x epoch.tree.fresh j (n₀+1) origin≤
      60000*Carry.cost c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX+4*trash.length+15 ∧
      ∃page,Enterable c post m b epoch fb x height nodeX dst frame source after page (dst.reg 58) false := by
  obtain ⟨fresh_,⟨updated,one⟩,page,agree,log⟩ := closed
  have fwd : Forward c fb (clean u.heap trash) c.page x epoch.tree.fresh j n₀ origin updated changed_
      (remaining∪excluded c m (surround before frame)) trash stack (remember u) :=
    ⟨one.growth_,one.same,one.page_,⟨rfl,rfl,fun _ _ => rfl⟩,⟨one.pending.raw,one.pending.cleanup,one.pending.head,one.pending.zero⟩,one.ready⟩
  obtain ⟨dst,y,time,go,charge,done,_,keep,_⟩ := stock.finish_runs fwd ⟨anchor.cursor,anchor.held⟩ live outside
  obtain ⟨events,freshEq,clock⟩ := plain_tail stock fwd.growth_
  obtain ⟨after_,forward,trace,tidy⟩ := done.trace
  obtain ⟨sub,observe⟩ := trace.tracks state.layers ⟨rfl,rfl,fun _ _ => rfl⟩
  have more : Tracks post b (clean u.heap trash) (clean after_.heap trash) := by
    apply observe.enlarge st_.growth_
    intro i hit away
    exact forward.effect.outside _ (fun bad => st_.apart i hit away (inside (trace.cover bad)))
  have steady := Tracks.close more (Finset.Subset.refl _) apart tidy
  have target := (desk.track steady).keep (mask_keep _ _)
  have stored := swept_frame eq same held apart
    ((show Disjoint own.keys frame.keys from Finset.disjoint_left.mpr dis).mono_left (trace.cover.trans inside))
    done.effect
  have pending := queued.move (after_sweep keep)
  have raw := log.mono (after_sweep keep)
  refine ⟨dst,time,go,by omega,page,target,stored,pending.2.1,⟨agree,?_,?_⟩,
    ⟨y,done.outcome,done.root_.symm,done.page_.trans (congrArg Word.ptr (agree _ (done.root_ ▸ early)).symm)⟩,?_,?_⟩
  · refine ⟨by rw [freshEq];exact fresh_.later,?_⟩
    rw [events,freshEq]
    exact fresh_.below
  · rw [done.log,done.degree_,events]
    change Raw _ _ _ _ (u.reg 57) (u.reg 45) _
    rw [one.page_,←one.same,←agree _ (state.limit _ sub.active)]
    exact raw
  · rw [events]
    exact pending.1
  · rw [events]
    exact pending.slots_ raw


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
