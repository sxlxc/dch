module

public import DCH.Hull.ChartBucketRisePatchCascadePublishOutcome
import Mathlib.Tactic

/-! Replay the control branch and recover the exact sibling recorded in the event log. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

structure Signal (page : ℕ→ℕ) (requested : List ℕ) (c : Config) (h : Rows 6)
    (fb : Row) (w : Word) (events : List Sentinels.Symbolic.Event) (after : Rows 6) : Prop where
  back : Readback page requested c h fb w events
  later : Kept (Arena.project h) (Arena.project after)

theorem Signal.earlier
    (last : Signal page requested c k fb tail events after)
    (raw : Raw pg c.tag k fb tail cursor events)
    (prior : Raw pg c.tag h fb w ptr events)
    (keep : Preserves h k) :
    Signal page requested c h fb w events after :=
  ⟨last.back.from_log raw prior,fun _ _ rd => last.later _ _ (NavigationSpliceRepack.projected keep _ _ rd)⟩

theorem signal {time peak}
    (data : Data c m h source fb first height parent a)
    (agree : Agree c first pg)
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (early : parent.1<first) (higher : j≤first)
    (fresh_ : Carry.Fresh first (height+1) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (ok : Prepared c fb u (c.page parent.1) a (m (c.page parent.1))
      (protect trash above) marker_ (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c pg (height+1) lhs) (key c pg (height+1) rhs) d de ls cell rs)
    (live : protect trash above⊆u.heap.keys)
    (pending : Suspended c u trash stack)
    (degree_ : u.reg 58=.scalar ((degree c.exponent:ℕ):ℝ))
    (inside : (a.mask (c.page parent.1)).toFinset⊆remaining)
    (less : above⊆remaining)
    (old : Raw pg c.tag (visible u.heap trash remaining) fb (u.reg 57) (.ptr (pg parent.1))
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events)
    (done : Step c fb u v (c.page parent.1) a (m (c.page parent.1))
      (protect trash above) (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c pg (height+1) lhs) (key c pg (height+1) rhs) d de ls cell rs)
    (branch : (2*degree c.exponent≤parent.2.arity ∧ Up.check.target u=some true ∧
        Rise.divide.Runs u v (Carry.work parent.2.arity) (u.size+Carry.space parent.2.arity)) ∨
       (parent.2.arity<2*degree c.exponent ∧ Up.check.target u=some false ∧
        Up.fit.Runs u v (Carry.work parent.2.arity) (u.size+Carry.space parent.2.arity)))
    (run : repair.Runs u dst time peak)
    (last : Signal page requested c (visible dst.heap trash above) fb (dst.reg 57)
      (growth c x first j (height+2) parent).events after) :
    Signal page requested c (visible u.heap trash remaining) fb (u.reg 57) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events after ∧
      Preserves v.heap dst.heap ∧
      Kept (Arena.project (visible v.heap trash above)) (Arena.project after) ∧
      (2*degree c.exponent≤parent.2.arity → let label := (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh
       label∈requested ∧ v.reg 45=.ptr (page label)) := by
  have raw := done.raw inside less
  have log := old.mono raw
  rw [←done.saved 57 (by decide)] at log
  have answer := done.answer j data agree tagged early (done.release ok live pending)
    ((done.saved 58 (by decide)).trans degree_)
  have reserve : protect trash above⊆v.heap.keys :=
    (live_mask ok.free live).trans (Payload.kept done.kept)
  rcases branch with ⟨full,test,call⟩|⟨room,test,call⟩
  · obtain ⟨t,record,appended,next_,ev,q,events_,name,addr,current⟩ :=
      dispatch_record answer fresh_ tagged full early higher agree reserve log
    obtain ⟨flag,_⟩ := next_.flag
    have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test
      (Routine.seq_runs 62 call (Routine.seq_runs 62 record flag))
    obtain rfl := PairPage.identical run exec
    rw [events_] at last current
    have distinct : ev.sibling∉siblings (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events := by
      rw [name];exact sibling_below fresh_
    obtain ⟨back,mem,hit⟩ := last.back.split current old distinct
    have pass : Kept (Arena.project (visible v.heap trash above)) (Arena.project after) :=
      fun _ _ rd => last.later _ _ (NavigationSpliceRepack.projected
        (masked_keep appended.available (Finset.Subset.refl _)) _ _ rd)
    refine ⟨⟨back,fun _ _ rd => pass _ _ (NavigationSpliceRepack.projected raw _ _ rd)⟩,
      appended.available,pass,fun _ => ?_⟩
    rw [name] at mem hit
    exact ⟨mem,addr.trans (congrArg Word.ptr hit.symm)⟩
  have closed := settle answer fresh_ tagged room agree log
  obtain ⟨flag,_⟩ := closed.flag
  have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test (Routine.seq_runs 62 call flag)
  obtain rfl := PairPage.identical run exec
  obtain ⟨_,fixed_⟩ := Carry.fits (z:=parent) tagged room x
  have same : (growth c x first j (height+2) parent).events=(growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events := by
    rw [Carry.growth_succ,Carry.next,fixed_];rfl
  rw [same] at last
  exact ⟨last.earlier log old raw,fun _ _ rd => rd,last.later,fun full => (Nat.not_lt_of_ge full room).elim⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
