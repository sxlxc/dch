module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterRead
import Mathlib.Tactic

/-! The sibling registration pass walks the recorded events once, taking 63 instructions and at most four new records per event. -/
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

theorem admitLoop_runs
    (state : Detached c u.heap m epoch)
    (clear : Vacancies c m u.heap page (siblings events))
    (available : Unused c (siblings events))
    (log : Raw page tag u.heap fb (u.reg 56) cursor events)
    (nil_ : u.reg 61=.nil)
    (flag : u.reg 55=flagWord (u.reg 56)) :
    ∃v post b,admitLoop.Runs u v (63*events.length+1) (u.size+4*events.length) ∧
      Admissions epoch page c m u.heap (siblings events) post b v.heap ∧ Passed u v := by
  induction events generalizing c m u cursor with
  | nil =>
    change u.reg 56=.nil at log
    have test : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,log,flagWord,nil_]
    exact ⟨u,c,m,(Routine.while_done (reg:=62) (body:=admitSibling) test).mono (by simp) (by simp),
      .nil,fun _ _ => rfl⟩
  | cons ev es ih =>
    obtain ⟨t,P,m',hd,test,go,blank,step,rest,free,raw,zero,again,saved⟩ :=
      read_sibling state clear available log nil_ flag
    obtain ⟨v,post,b,run,done,passed⟩ := ih step.detached rest free raw zero again
    have size := go.output_size
    rw [List.length_cons]
    exact ⟨v,post,b,(Routine.while_step test go run).mono (by omega) (by omega),
      .add blank step done,fun j hi => (passed j hi).trans (saved j hi)⟩

def admissionArgs : Split.Log.Code := ops [.assignment (.copy 45 60),.assignment (.copy 57 56),.assignment (.clear 61)]
def working (u : Split.Log.Mem) := ((u.put 60 (u.reg 45)).put 56 (u.reg 57)).put 61 .nil
def exposeRoot : Split.Log.Code := assign (.copy 60 45)
def sweep : Local := .seq 62 (markStack.code 62) (.seq 62 admitLoop (exposeRoot.code 62))
def enter (root : Bool) : Local := .seq 62 (admissionArgs.code 62)
  (if root then .seq 62 admitPage sweep else sweep)

def jobs (i : ℕ) (root : Bool) (events : List Sentinels.Symbolic.Event) :=
  if root then i::siblings events else siblings events

theorem sweep_runs
    (state : Detached c u.heap m epoch)
    (clear : Vacancies c m u.heap page (siblings events))
    (available : Unused c (siblings events))
    (log : Raw page tag u.heap fb (u.reg 56) cursor events)
    (nil_ : u.reg 61=.nil) :
    ∃v post b,sweep.Runs u v (63*events.length+6) (u.size+4*events.length) ∧
      Admissions epoch page c m u.heap (siblings events) post b v.heap ∧
      v.reg 45=u.reg 60 ∧ Passed u v := by
  obtain ⟨t,post,b,run,done,keep⟩ := admitLoop_runs (u:=marked u) state clear available log nil_ rfl
  let v := t.put 45 (t.reg 60)
  have last : exposeRoot.exec t=some v := rfl
  have call := Routine.seq_runs 62 (markStack.sound 62 (markStack_exec nil_)).1
    (Routine.seq_runs 62 run (exposeRoot.sound 62 last).1)
  have sz : t.size≤u.size+4*events.length := run.output_size
  refine ⟨v,post,b,call.mono ?_ ?_,done,keep 60 (by decide),?_⟩
  · change 2+1+(63*events.length+1+1+1)≤_
    omega
  · change max u.size (max (u.size+4*events.length) t.size)≤_
    omega
  · intro i hi
    rw [show v.reg i=t.reg i from Function.update_of_ne (show i≠45 by omega) _ _,keep i hi]
    simp [marked,Store.put,show i≠55 by omega]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
