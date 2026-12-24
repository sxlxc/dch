module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterSteps
import Mathlib.Tactic

/-! Consume each event by reading its sibling page pointer. The registry update uses only the first 47 registers, leaving the log cursor live. -/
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

def siblings (events : List Sentinels.Symbolic.Event) := events.map Sentinels.Symbolic.Event.sibling

def advance : Split.Log.Code := ops [.read 56 1 45,.read 56 2 56]
def admitSibling : Local := .seq 62 (advance.code 62) (.seq 62 admitPage (markStack.code 62))
def admitLoop : Local := .repeatWhile testStack 62 admitSibling

def Passed (u v : Split.Log.Mem) := ∀i : Fin 63,57≤ i.val → v.reg i=u.reg i

theorem read_sibling
    (state : Detached c u.heap m epoch)
    (clear : Vacancies c m u.heap page (siblings (ev::events)))
    (available : Unused c (siblings (ev::events)))
    (log : Raw page tag u.heap fb (u.reg 56) cursor (ev::events))
    (nil_ : u.reg 61=.nil)
    (flag : u.reg 55=flagWord (u.reg 56)) :
    ∃v post b hd,testStack.target u=some true ∧ admitSibling.Runs u v 61 (u.size+4) ∧
      Blank c m u.heap (page ev.sibling) hd ∧
      NewPage c post m b u.heap v.heap epoch ev.sibling (page ev.sibling) hd ∧
      Vacancies post b v.heap page (siblings events) ∧
      Unused post (siblings events) ∧
      Raw page tag v.heap fb (v.reg 56) (.ptr (page ev.old)) events ∧
      v.reg 61=.nil ∧ v.reg 55=flagWord (v.reg 56) ∧ Passed u v := by
  obtain ⟨j,row,a,ptr,rd,prev,current,_,_,_,tailLog⟩ := log
  have test : testStack.target u=some true := by
    simp [testStack,Comparison.target,flag,ptr,flagWord,nil_]
  change Vacancies c m u.heap page (ev.sibling::siblings events) at clear
  change Unused c (ev.sibling::siblings events) at available
  cases clear with
  | @add _ _ _ hd _ blank rest =>
    let arg := (u.put 45 (.ptr (page ev.sibling))).put 56 (row 2)
    have exec : advance.exec u=some arg := by
      simp [advance,arg,ops,Script.exec,Atom.exec,Store.put,ptr,rd,current]
    obtain ⟨t,post,b,run,step,_,_,_⟩ := admitPage_runs (src:=arg) state blank.vacant
      (available.2 _ List.mem_cons_self) rfl
    have preserved (i : Fin 63) (hi : 47≤ i.val) := untouched (R:=47) (K:=16) run i hi
    have zero : t.reg 61=.nil := (preserved 61 (by decide)).trans nil_
    have last := (markStack.sound 62 (markStack_exec zero)).1
    have all_ := Routine.seq_runs 62 (advance.sound 62 exec).1 (Routine.seq_runs 62 run last)
    have size : t.size≤u.size+4 := run.output_size
    refine ⟨marked t,post,b,hd,test,all_.mono (by decide) ?_,blank,step,rest.register step,
      available.remaining_ step,?_,zero,rfl,?_⟩
    · change max u.size (max (u.size+4) t.size)≤_
      omega
    · rw [prev] at tailLog
      change Raw page tag t.heap fb (t.reg 56) _ _
      rw [preserved 56 (by decide)]
      exact tailLog.project step.project
    · intro i hi
      rw [show (marked t).reg i=t.reg i from Function.update_of_ne (show i≠55 by omega) _ _,preserved i (by omega)]
      simp [arg,Store.put,show i≠56 by omega,show i≠45 by omega]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
