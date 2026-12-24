module

public import DCH.Hull.ChartBucketRisePatchCascadePublishReturn
public import DCH.Hull.ChartBucketRisePatchEndpointRun
import Mathlib.Tactic

/-! State the remaining layout obligation solely for a completed execution of the overflowing branch, including the selected ancestor stack. Equal keys and compact insertions do not need it. -/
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
def Installed (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf)
    (height : ℕ) (nodeX : Tier (height+1)) (dst : Split.Log.Mem) (frame source after : Rows 6) :=
  ∃P b' v page hasRoot,
    Filed c post P m b b' epoch fb x height nodeX v dst frame source after page hasRoot ∧
    ∀{n} {t : Tier (n+1)},Staged c P epoch x dst n t →
      Lit post P (mask (mask v.heap frame.keys) (images post b)) fb (n+1) t ∧
      Placed (reopen P t.1) b' (mask dst.heap frame.keys) source (Split.staged c epoch x) fb

def SplitLayout : Prop :=
  ∀{c post : Config} {m b : Fleet} {own frame source : Rows 6} {epoch : Epoch} {fb : Row}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ} {height : ℕ} {nodeX : Tier (height+1)}
    {x : Leaf} {i : ℕ} {before mid afterW : Seek.Full} {extra : Fin 16→Word} {u dst : Split.Log.Mem}
    {r : Splice} {q : Rows 6} {w : Word} {remaining : Finset ℕ},
    256≤c.exponent → Packet.Current c epoch → before.heap=own ∪ frame → own.Disjoint frame →
    Archive c own m epoch (frozen c m own) fb → Stream.Stable c own m epoch fb w →
    StoredTree c m own source epoch fb ids layout_ marks height nodeX → Assigned ids height nodeX →
    Preserves source (frozen c m own) → Catalog c source epoch fb →
    SideAt fb c.tag source i (.key (Key.named c.tag x)) →
    before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ) →
    Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q →
    Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame) →
    2*degree c.exponent≤(bottom c x height nodeX).2.arity →
    unwindEntries.Runs u dst (Rise.price c epoch x+1+registerCost c epoch x)
      (u.size+Rise.cap c epoch x+registerCost c epoch x) →
    Registered c post m b epoch fb x height nodeX dst frame source u.heap →
    Installed c post m b epoch fb x height nodeX dst frame source u.heap

theorem overfull (miss : ¬Fits c epoch x) (root_ : epoch.tree.root=.live (height+1) nodeX) :
    order c x (height+1) nodeX≠.eq ∧ 2*degree c.exponent≤(bottom c x height nodeX).2.arity := by
  have no : ¬(order c x (height+1) nodeX=.eq ∨
      (bottom c x height nodeX).2.arity<2*degree c.exponent) := by
    intro holds
    apply miss
    intro n t ht
    have eq := ht.symm.trans root_
    obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
    obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
    exact holds
  exact ⟨fun hit => no (.inl hit),Nat.le_of_not_gt (fun small => no (.inr small))⟩

theorem underway
    (layout : SplitLayout)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb source w)
    (tree_ : StoredTree c m (mask before.heap frame.keys) source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (miss : ¬Fits c epoch x)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin 16→Word) :
    ∃dst,Entry.program.Runs (before.extend extra) dst (Entry.budget N M c epoch x) (Entry.room before c epoch x) ∧
      ∃post b mid afterW r q u,Begun c post m b (mask before.heap frame.keys) frame source epoch fb
        height nodeX ids layout_ x i before mid afterW extra u r q ∧
        Installed c post m b epoch fb x height nodeX (RegisterMap.gather Up.mapRegs dst) frame source u.heap := by
  have state := tree_.ready
  obtain ⟨eq,dis⟩ := extracted old.keep
  obtain ⟨no,full⟩ := overfull miss state.root_
  obtain ⟨stop,go,out⟩ := begin_runs limit compareTime before extra eq dis old.archive old.stable state
    old.payload old.keys_ x input query atNode side degree_
  rcases out with hit|⟨post,b,mid,afterW,r,q,start_⟩
  · exact (no hit.1).elim
  have plan := schedule tree_ old.archive old.stable logical eq dis x
  have pos : 0<degree c.exponent := by unfold degree;positivity
  obtain ⟨dst,run,done⟩ := unwindEntries_runs start_ state eq degree_ dis old.archive old.stable old.payload input plan pos full
  have placed := layout large logical eq dis old.archive old.stable tree_ covered old.payload old.keys_
    input degree_ start_ plan full run done
  obtain ⟨_,_,_,top⟩ := start_.stack
  have test : Up.check.target (RegisterMap.gather Up.mapRegs stop)=
      some (decide (2*degree c.exponent≤(bottom c x height nodeX).2.arity)) := top.full
  rw [decide_eq_true full] at test
  have body := Routine.branch_runs (P:=unwindEntries) (Q:=ascend) test run
  have wide := RegisterMap.runs (Routine.branch Up.check unwindEntries ascend) Up.mapRegs stop.reg body
  rw [RegisterMap.store_gather] at wide
  have size := start_.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine ⟨_,(go.on_miss no wide).mono ?_ ?_,post,b,mid,afterW,r,q,_,start_,?_⟩
  · unfold Entry.budget directTime ascentTime;omega
  · unfold Entry.room peak;omega
  · rw [RegisterMap.gather_store];exact placed

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
