module

public import DCH.Hull.ChartBucketRisePatchCascadeNote
import Mathlib.Tactic

/-! The log and all captured separator witnesses can live strictly outside every outstanding parent and the sweep list. -/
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

def visible (h : Rows 6) (trash : List ℕ) (upper : Finset ℕ) :=
  mask h (protect trash upper)

theorem visible_project (h : Rows 6) (trash : List ℕ) (upper : Finset ℕ) :
    Arena.project (F:=4) (visible h trash upper) = region (clean h trash) upper := by
  rw [visible,mask_project]
  exact after_clean _ _ _

theorem masked_keep {B : Finset ℕ} (keep : Preserves h k) (less : B⊆A) :
    Preserves (mask h A) (mask k B) := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  rw [lookup_mask _ (fun hit => off (less hit))]
  exact keep _ _ rd

theorem store_log {js : List ℕ}
    (temp : Payload.Temp h (mask h A) k q js)
    (live : A⊆h.keys) :
    Preserves q (mask k A) := by
  intro i row rd
  have off : i∉A := by
    have hit := Finmap.mem_of_lookup_eq_some rd
    change i∈q.keys at hit
    rw [temp.archive.keys,mask_keys] at hit
    rcases Finset.mem_union.mp hit with old|new_
    · exact (Finset.mem_sdiff.mp old).2
    · exact fun hi => Finset.disjoint_left.mp temp.physical.fresh (live hi) new_
  rw [lookup_mask _ off]
  exact temp.reads _ _ rd

theorem Appended.pending
    (ok : Appended u v) (live : trash.toFinset⊆u.heap.keys)
    (old : Suspended c u trash stack) :
    Suspended c v trash stack := by
  let s := v.put 57 (u.reg 57)
  have kept (i) (hit : i∈trash) : s.heap.lookup i=u.heap.lookup i := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (live (List.mem_toFinset.mpr hit))
    exact (ok.available _ _ rd).trans rd.symm
  have same (i : Fin 63) (high : 56≤ i.val) : s.reg i=u.reg i := by
    by_cases eq : i=57
    · subst i;rfl
    · exact (Function.update_of_ne eq _ _).trans (ok.saved _ eq (by omega))
  have done := resume old kept same
  exact ⟨done.raw,done.cleanup,done.head,done.zero⟩

theorem Appended.anchor
    (ok : Appended u v) (anchor : AnchorLive u trash marker_) :
    AnchorLive v trash marker_ :=
  ⟨(ok.saved 59 (by decide) (by decide)).trans anchor.cursor,
    Payload.kept (masked_keep ok.available (Finset.Subset.refl _)) anchor.held⟩

theorem Appended.defer
    (ok : Appended u v) (live : trash.toFinset⊆u.heap.keys)
    (old : Deferred c fb x first j height nodeX lhs rhs page above trash stack u d de)
    (pins : ReturnPins c page u height lhs rhs d de) :
    Deferred c fb x first j height nodeX lhs rhs page above trash stack v d de ∧
      ReturnPins c page v height lhs rhs d de := by
  have keep : Kept (region (clean u.heap trash) above) (region (clean v.heap trash) above) := by
    rw [←visible_project,←visible_project]
    exact NavigationSpliceRepack.projected (masked_keep ok.available (Finset.Subset.refl _))
  exact ⟨⟨old.growth_,old.same,(ok.saved 47 (by decide) (by decide)).trans old.left_,
      (ok.saved 45 (by decide) (by decide)).trans old.right_,
      (ok.saved 1 (by decide) (by decide)).trans old.first_,
      (ok.saved 2 (by decide) (by decide)).trans old.second_,ok.pending live old.pending,
      old.agree,Carry.to_slot (old.low.mono keep),Carry.to_slot (old.high.mono keep)⟩,
    ⟨pins.left.mono (NavigationSpliceRepack.projected ok.available),pins.right.mono (NavigationSpliceRepack.projected ok.available),
      (ok.saved 58 (by decide) (by decide)).trans pins.degree_⟩⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
