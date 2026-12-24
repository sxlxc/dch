module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterLoop
import Mathlib.Tactic

/-! Register a new root if one was created, then consume all pending sibling admissions. Keep the root, original event head and degree available to the relocation pass. -/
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

theorem enter_runs {hasRoot : Bool}
    (state : Detached c u.heap m epoch)
    (clear : Vacancies c m u.heap page (jobs i hasRoot events))
    (available : Unused c (jobs i hasRoot events))
    (log : Raw page tag u.heap fb (u.reg 57) cursor events)
    (head : hasRoot=true → u.reg 45=.ptr (page i)) :
    ∃v post b,(enter hasRoot).Runs u v (63*events.length+67) (u.size+4*events.length+4) ∧
      Admissions epoch page c m u.heap (jobs i hasRoot events) post b v.heap ∧
      v.reg 45=u.reg 45 ∧ v.reg 57=u.reg 57 ∧ v.reg 58=u.reg 58 := by
  have args : admissionArgs.exec u=some (working u) := by
    simp [admissionArgs,working,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have first_ := (admissionArgs.sound 62 args).1
  cases hasRoot with
  | false =>
    obtain ⟨v,post,b,run,done,addr,passed⟩ :=
      sweep_runs (u:=working u) state clear available log rfl
    have call := Routine.seq_runs 62 first_ run
    refine ⟨v,post,b,call.mono ?_ ?_,done,addr,passed 57 (by decide),passed 58 (by decide)⟩
    · change 6+1+(63*events.length+6)≤_;omega
    · change max u.size (u.size+4*events.length)≤_;omega
  | true =>
    change Vacancies c m u.heap page (i::siblings events) at clear
    change Unused c (i::siblings events) at available
    cases clear with
    | @add _ _ _ hd _ blank rest =>
      obtain ⟨s,P,m',go,step,_,_,_⟩ := admitPage_runs (src:=working u) state blank.vacant
        (available.2 _ List.mem_cons_self) (head rfl)
      have keep (j : Fin 63) (hi : 47≤ j.val) := untouched (R:=47) (K:=16) go j hi
      have raw : Raw page tag s.heap fb (s.reg 56) cursor events := by
        rw [keep 56 (by decide)]
        exact log.project step.project
      have nil_ : s.reg 61=.nil := keep 61 (by decide)
      obtain ⟨v,post,b,run,done,addr,passed⟩ :=
        sweep_runs step.detached (rest.register step) (available.remaining_ step) raw nil_
      have call := Routine.seq_runs 62 first_ (Routine.seq_runs 62 go run)
      have size : s.size≤u.size+4 := go.output_size
      refine ⟨v,post,b,call.mono ?_ ?_,.add blank step done,
        addr.trans (keep 60 (by decide)),(passed 57 (by decide)).trans (keep 57 (by decide)),
        (passed 58 (by decide)).trans (keep 58 (by decide))⟩
      · change 6+1+(53+1+(63*events.length+6))≤_;omega
      · change max u.size (max (u.size+4) (s.size+4*events.length))≤_;omega


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
