module

public import DCH.Hull.ChartBucketRisePatchClimb
import Mathlib.Tactic

/-! Drain the actual scratch spine after ascending to the root, then free its temporarily allocated top continuation. Both traversals and releases are charged. -/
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

def arm : Split.Log.Code := ops [.assignment (.copy 59 55),.assignment (.copy 60 (Arena.head 59)),
  .assignment (.clear (Arena.null 59))]
def armed (u : Split.Log.Mem) := ((u.put 55 (u.reg 59)).put (Arena.head 59) (u.reg 60)).put (Arena.null 59) .nil
def drain : Routine 63 6 := .seq 62 (arm.code 62) (.seq 62 (Arena.sweep 59 4) (Arena.freePtr (R:=59) (F:=4) 55))

structure AnchorLive (s : Split.Log.Mem) (trash : List ℕ) (marker_ : ℕ) : Prop where
  cursor : s.reg 59=.ptr marker_
  held : marker_∈(clean s.heap trash).keys

structure Drained (s v : Split.Log.Mem) (trash : List ℕ) (marker_ : ℕ) : Prop where
  heap : v.heap=(clean s.heap trash).erase marker_
  count : v.size+trash.length+1=s.size
  reg : ∀i : Fin 63,i<59 → i≠55 → v.reg i=s.reg i

theorem drain_runs (ready : Suspended c u trash []) (saved : AnchorLive u trash marker_) :
    ∃v,drain.Runs u v (4*trash.length+10) u.size ∧ Drained u v trash marker_ := by
  have arm_ : arm.exec u=some (armed u) := rfl
  have first : (armed u).reg (Arena.head 59)=Arena.front trash .nil := by
    simp [armed,Store.put,Arena.head,Arena.null,ready.head]
  obtain ⟨b,go,rows,_,_,kept⟩ := ready.cleanup.sweep (s:=armed u) first rfl
  have same : b.heap=clean u.heap trash := by
    rw [rows]
    apply Finmap.ext_lookup
    intro i
    simp only [Arena.clearedRows_lookup,clean,mask_lookup,List.mem_toFinset]
    rfl
  have ptr_ : b.reg 55=.ptr marker_ := (kept 55).trans saved.cursor
  have live : marker_∈b.heap := by rw [same];exact Finmap.mem_keys.mp saved.held
  have last := Arena.freePtr_runs (R:=59) (F:=4) b _ ptr_ live
  have call := Routine.seq_runs 62 (arm.sound 62 arm_).1 (Routine.seq_runs 62 go last)
  refine ⟨_,call.mono ?_ (max_le le_rfl (max_le le_rfl go.output_size)),congrArg (fun h => h.erase marker_) same,?_,?_⟩
  · have cost_ : arm.cost=6 := by decide
    omega
  · change (b.heap.erase marker_).keys.card+trash.length+1=u.heap.keys.card
    have count := Finset.card_sdiff_add_card_eq_card ready.cleanup.live
    rw [List.toFinset_card_of_nodup ready.cleanup.nodup] at count
    have len : b.heap.keys.card+trash.length=u.heap.keys.card := by rw [rows,Arena.clearedRows_keys];exact count
    have live₀ := Finmap.mem_keys.mpr live
    rw [Finmap.keys_erase,Finset.card_erase_of_mem live₀]
    have pos := Finset.card_pos.mpr ⟨_,live₀⟩
    omega
  · intro i lo ne
    have same_ : b.reg i=(armed u).reg i := kept ⟨i.val,by omega⟩
    change b.reg i=_
    rw [same_]
    have h₀ : i≠Arena.head 59 := by change i≠59; omega
    have h₁ : i≠Arena.null 59 := by change i≠62; omega
    simp [armed,Store.put,h₀,h₁,ne]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
