module

public import DCH.Hull.ChartBucketRisePatchCascadeSelect
import Mathlib.Tactic

/-! Execute the physical branch, charging the optional log writes only when a sibling is created. -/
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

structure Safe (u v : Split.Log.Mem) (a : Layout) (p : ℕ) (trash : List ℕ)
    (remaining above : Finset ℕ) : Prop where
  live : protect trash above⊆v.heap.keys
  saved : ∀i : Fin 63,58≤ i.val → v.reg i=u.reg i
  kept : Preserves (a.kept p u.heap) v.heap
  exposed : Preserves (visible u.heap trash remaining) (visible v.heap trash above)

theorem repair_runs
    (data : Data c m h source fb first height parent a)
    (agree : Agree c first page)
    (tagged : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (early : parent.1<first) (higher : j≤first) (positive : 0<degree c.exponent)
    (fresh_ : Carry.Fresh first (height+1) (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (ok : Prepared c fb u (c.page parent.1) a (m (c.page parent.1))
      (protect trash above) marker_ (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c page (height+1) lhs) (key c page (height+1) rhs) d de ls cell rs)
    (live : protect trash above⊆u.heap.keys)
    (pending : Suspended c u trash stack)
    (degree_ : u.reg 58=.scalar ((degree c.exponent:ℕ):ℝ))
    (inside : (a.mask (c.page parent.1)).toFinset⊆remaining)
    (less : above⊆remaining)
    (old : Raw page c.tag (visible u.heap trash remaining) fb (u.reg 57) (.ptr (page parent.1))
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).events) :
    ∃v,repair.Runs u v (Carry.work parent.2.arity+60) (u.size+Carry.space parent.2.arity+2) ∧
      Safe u v a (c.page parent.1) trash remaining above ∧
      Result c fb x first j (height+1) parent above trash stack v a.descriptor := by
  obtain ⟨v,done,branch⟩ := select ok live positive
  have raw := done.raw inside less
  have log := old.mono raw
  rw [←done.saved 57 (by decide)] at log
  have answer := done.answer j data agree tagged early (done.release ok live pending)
    ((done.saved 58 (by decide)).trans degree_)
  have reserve : protect trash above⊆v.heap.keys :=
    (live_mask ok.free live).trans (Payload.kept done.kept)
  have safe {dst : Split.Log.Mem}
      (reg : ∀i : Fin 63,58≤ i.val → dst.reg i=v.reg i)
      (keep : Preserves v.heap dst.heap) :
      Safe u dst a (c.page parent.1) trash remaining above :=
    ⟨reserve.trans (Payload.kept keep),fun i hi => (reg i hi).trans (done.saved i (by omega)),
      fun _ _ rd => keep _ _ (done.kept _ _ rd),
      fun _ _ rd => masked_keep keep (Finset.Subset.refl _) _ _ (raw _ _ rd)⟩
  rcases branch with ⟨full,test,call⟩|⟨room,test,call⟩
  · obtain ⟨t,run,appended,next_⟩ := dispatch answer fresh_ tagged full early higher agree reserve log
    obtain ⟨last,flag⟩ := next_.flag
    have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test
      (Routine.seq_runs 62 call (Routine.seq_runs 62 run last))
    have size : v.size≤u.size+Carry.space parent.2.arity := call.output_size
    have same : t.size=v.size+2 := appended.size
    have ptr : t.reg 1=.ptr a.descriptor := by
      rw [appended.saved 1 (by decide) (by decide)]
      rcases done.result with ⟨room,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,two,_,_⟩
      · exact (Nat.not_lt.mpr full room).elim
      · exact two.first_
    refine ⟨flaggedPair t,exec.mono ?_ ?_,safe ?_ appended.available,Or.inr ⟨flag,ptr⟩⟩
    · change Carry.work parent.2.arity+1+(50+1+4)+1≤_;omega
    · change max u.size (max (u.size+Carry.space parent.2.arity) (max (v.size+2) t.size))≤_;omega
    · intro i hi
      simp [flaggedPair,marked,Store.put,show i≠54 by omega,show i≠55 by omega]
      exact appended.saved i (by omega) (by omega)
  have closed := settle answer fresh_ tagged room agree log
  obtain ⟨last,flag⟩ := closed.flag
  have exec := Routine.branch_runs (P:=overflow) (Q:=compact) test (Routine.seq_runs 62 call last)
  have size : v.size≤u.size+Carry.space parent.2.arity := call.output_size
  refine ⟨flaggedOne v,exec.mono ?_ ?_,safe ?_ (fun _ _ rd => rd),Or.inl flag⟩
  · change Carry.work parent.2.arity+1+3+1≤_;omega
  · change max u.size (max (u.size+Carry.space parent.2.arity) v.size)≤_;omega
  · intro i hi
    simp [flaggedOne,Store.put,show i≠54 by omega,show i≠55 by omega]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
