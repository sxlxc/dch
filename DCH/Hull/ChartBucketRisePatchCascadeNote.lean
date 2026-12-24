module

public import DCH.Hull.ChartBucketRisePatchCascadeAnswer
import Mathlib.Tactic

/-! Append a split to the physical relocation log using only scratch registers and the designated log head. -/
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

def scratch : Fin 14 ↪ Fin 63 :=
  ⟨fun i => ⟨14+i.val,by omega⟩,fun _ _ eq => Fin.ext (by
    have := congrArg Fin.val eq
    simp only at this
    omega)⟩

def inputs : Split.Log.Code := ops [
  .assignment (.copy 47 14), .assignment (.copy 45 15), .assignment (.copy 57 17)]

def output : Split.Log.Code := assign (.copy 22 57)

def note : Local := Routine.seq 62 (inputs.code 62)
  (.seq 62 (RegisterMap.program Split.Log.capture scratch) (output.code 62))

structure Appended (s t : Split.Log.Mem) : Prop where
  available : Preserves s.heap t.heap
  saved : ∀i : Fin 63,i≠57 → (i.val<14 ∨ 28≤ i.val) → t.reg i=s.reg i
  size : t.size=s.size+2

theorem note_runs
    (support : Preserves h u.heap)
    (left : Region u.heap h fb tag (page ev.old) 3 (Key.named tag ev.leftHigh))
    (right : Region u.heap h fb tag (page ev.sibling) 2 (Key.named tag ev.rightLow))
    (l : u.reg 47=.ptr (page ev.old)) (r : u.reg 45=.ptr (page ev.sibling))
    (tail : Raw page tag h fb (u.reg 57) (u.reg 47) events) :
    ∃v,note.Runs u v 50 (u.size+2) ∧ Appended u v ∧
      ∃q i a,Payload.Temp u.heap h v.heap q [i,a] ∧
        Raw page tag q fb (v.reg 57) (.ptr (page ev.parent)) (ev::events) := by
  let staged := ((u.put 14 (u.reg 47)).put 15 (u.reg 45)).put 17 (u.reg 57)
  have exec : inputs.exec u=some staged := by
    simp [staged,inputs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  let t := RegisterMap.gather scratch staged
  have fst : t.reg 0=u.reg 47 := rfl
  have snd : t.reg 1=u.reg 45 := rfl
  have prev : t.reg 3=u.reg 57 := rfl
  obtain ⟨b,q,a,i,run,temp,_,_,_,raw⟩ := Split.Log.capture_runs (page:=page) t ev support left right
    (fst.trans l) (snd.trans r) (by rw [prev,fst];exact tail)
  let res := RegisterMap.store scratch staged.reg b
  have body := RegisterMap.runs Split.Log.capture scratch staged.reg run
  unfold t at body
  rw [RegisterMap.store_gather] at body
  let v := res.put 57 (res.reg 22)
  have last : output.exec res=some v := rfl
  have call := Routine.seq_runs 62 (inputs.sound 62 exec).1 (Routine.seq_runs 62 body (output.sound 62 last).1)
  have size : res.size=u.size+2 := by
    change b.heap.keys.card=u.heap.keys.card+2
    rw [temp.physical.keys,Finset.card_union_of_disjoint temp.physical.fresh,
      List.toFinset_card_of_nodup temp.unique]
    rfl
  refine ⟨v,call.mono (by decide) ?_,⟨temp.physical.base,?_,size⟩,q,i,a,temp,?_⟩
  · change max u.size (max (u.size+2) res.size) ≤ u.size+2
    omega
  · intro j ne out
    have free (i : Fin 14) : scratch i≠j := by
      intro eq
      have val := congrArg Fin.val eq
      change 14+i.val=j.val at val
      omega
    have keep : res.reg j=staged.reg j := RegisterMap.outside scratch staged.reg b.reg free
    rw [show v.reg j=res.reg j from Function.update_of_ne ne _ _,keep]
    simp [staged,Store.put,show j≠14 by omega,show j≠15 by omega,show j≠17 by omega]
  · have ptr : v.reg 57=b.reg 8 := RegisterMap.inside scratch staged.reg b.reg 8
    rw [ptr];exact raw


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
