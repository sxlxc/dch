module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterEffects
import Mathlib.Tactic

/-! The event list determines each pending physical sibling address. Old entries survive changes to other logical names. -/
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

theorem same_siblings {p' : ℕ→ℕ}
    (first_ : Raw page tag h fb w ptr events)
    (second_ : Raw p' tag h fb w tail events) :
    ∀i∈siblings events,p' i=page i := by
  induction events generalizing w ptr tail with
  | nil => simp [siblings]
  | cons ev es ih =>
    obtain ⟨j,row,_,rfl,rd,_,addr,_,_,_,rest⟩ := first_
    obtain ⟨i,r,_,ptr',read,_,next_,_,_,_,more⟩ := second_
    obtain rfl := Word.ptr.inj ptr'
    obtain rfl := Option.some.inj (rd.symm.trans read)
    intro i hit
    change i∈ev.sibling::siblings es at hit
    rcases List.mem_cons.mp hit with rfl|mem
    · exact Word.ptr.inj (next_.symm.trans addr)
    · exact ih rest more i mem

theorem Blank.hideSource
    (old : Blank post b h i hd) (keep : Preserves source (mask k {i,hd})) :
    Blank post b (mask h source.keys) i hd := by
  have small := Payload.kept keep
  rw [mask_keys] at small
  exact old.hide (fun bad => (Finset.mem_sdiff.mp (small bad)).2 (by simp))
    (fun bad => (Finset.mem_sdiff.mp (small bad)).2 (by simp))

theorem masks {S T : Finset ℕ} : mask (mask h S) T=mask (mask h T) S := by
  rw [mask_union,mask_union,Finset.union_comm]

def Pending (post : Config) (b : Fleet) (source h : Rows 6) (fb : Row) (tag : Point→ℕ)
    (w : Word) (events : List Sentinels.Symbolic.Event) :=
  Unused post (siblings events) ∧ Preserves source h ∧
    ∃page ptr,Raw page tag h fb w ptr events ∧ Vacancies post b (mask h source.keys) page (siblings events)

theorem Pending.move
    (old : Pending post b source h fb tag w events)
    (keep : Preserves h k) :
    Pending post b source k fb tag w events := by
  obtain ⟨fresh_,support,page,ptr,log,slots⟩ := old
  exact ⟨fresh_,fun _ _ rd => keep _ _ (support _ _ rd),page,ptr,log.mono keep,
    slots.move (masked_keep keep (Finset.Subset.refl _))⟩

theorem Pending.slots_
    (old : Pending post b source h fb tag w events)
    (raw : Raw page tag h fb w cursor events) :
    Vacancies post b (mask h source.keys) page (siblings events) := by
  obtain ⟨_,_,prev,_,log,slots⟩ := old
  exact slots.relocate (fun _ _ rd => rd) (fun _ _ hit => hit) (same_siblings log raw)

theorem later_split
    (old : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs) :
    first+1<(growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh := by
  let z := Carry.child c x (height+1) parent
  let b := growth c x first z.1 height (Carry.child c x height z)
  have next_ := Carry.growth_succ c x first parent.1 height z
  rw [next_,Carry.next] at old ⊢
  cases eq : (fixPage c x height z b).ret with
  | one =>
    rw [eq,Sentinels.Symbolic.attach] at old
    contradiction
  | two => exact Nat.succ_lt_succ (later _ _ _ _ _ _)

theorem Origin.unused {j : ℕ}
    (start_ : Origin c post m b own epoch)
    (later : epoch.tree.fresh+1<j) : ¬post.active j := by
  intro hit
  rcases (start_.growth_.active _).mp hit with rfl|mem
  · exact Nat.lt_irrefl _ later
  · have small := start_.limit _ mem
    omega

theorem supply_more
    (st : Origin c post m b own epoch)
    (fresh_ : Carry.Fresh epoch.tree.fresh (height+1) (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (tagged : (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (named : ev.sibling=(growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh)
    (old : Unused post (siblings (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events)) :
    Unused post (siblings (ev::(growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events)) := by
  have later := later_split tagged
  refine ⟨List.nodup_cons.mpr ⟨?_,old.1⟩,?_⟩
  · intro mem
    obtain ⟨e,hit,eq⟩ := List.mem_map.mp mem
    have small := fresh_.below e hit e.sibling (by simp)
    rw [eq,named] at small
    exact Nat.lt_irrefl _ small
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|prior
    · rw [named];exact st.unused later
    · exact old.2 _ prior


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
