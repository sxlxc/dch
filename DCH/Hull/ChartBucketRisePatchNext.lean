module

public import DCH.Hull.ChartBucketRisePatchSeedExecute
import Mathlib.Tactic

/-! Follow the returned root into a second edit using the actual heap, without an injected agenda or staged program input. -/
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


def probe := routed (Routine.skip 63 6)

def Receipt (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (i : ℕ) (w : Word) (before : Seek.Full) (extra : Fin 16→Word)
    (remaining : Finset ℕ) (dst : Up.Wide) :=
  (Exact c m own frame source epoch fb height t ids layout_ x w dst ∧
    Accessible c m own source (Split.inserted c epoch x) fb height t ids layout_) ∨
  (ReturnedOne c m own frame source epoch fb height t ids layout_ x i before extra remaining dst ∧
    Reclaimed c own frame source epoch x (bottom c x height t) layout_ remaining before.heap dst.heap) ∨
  Forked c m own frame source epoch fb height t ids layout_ x i before extra remaining
    (RegisterMap.gather Up.mapRegs dst)

theorem probe_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (access : Accessible c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) :
    ∃remaining dst,Agenda c m own source epoch fb height nodeX ids layout_ x remaining ∧
      probe.Runs (before.extend extra) dst (directTime N M c epoch x+3) (peak before c epoch x) ∧
      Receipt c m own frame source epoch fb height nodeX ids layout_ x i w before extra remaining dst := by
  obtain ⟨remaining,agenda,done⟩ := route_runs limit compareTime before extra eq dis old stable access
    keys labels x input query atNode side degree_ positive (Routine.skip 63 6)
  rcases done with ⟨dst,run,hit|one_⟩|⟨v,pass,both⟩
  · exact ⟨_,dst,agenda,run.mono (Nat.le_add_right ..) le_rfl,Or.inl hit⟩
  · exact ⟨_,dst,agenda,run.mono (Nat.le_add_right ..) le_rfl,Or.inr (Or.inl one_)⟩
  obtain ⟨dst,run,back⟩ := pass.resume (Routine.skip_runs v)
  have space : v.size≤peak before c epoch x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,begun,edit,_⟩ := both
    have paid := entries_le access.ready.root_ begun.entered.lessOrGreater (order c x (height+1) nodeX)
    have repair := edit
    unfold BottomCut at repair
    dsimp only at repair
    obtain ⟨_,_,_,_,_,_,_,div⟩ := repair.made
    have raw := div.size
    have arity := begun.stage.prep.length
    have budget := begun.stage.prep.budget
    have enter := begun.size.trans (Nat.add_le_add_left (count_le (c:=c) x access.ready.root_) _)
    have ol := div.ordinary
    have or_ := div.ordinary'
    have nl := div.history
    have nr := div.history'
    obtain ⟨size,g⟩ := splitSize begun.checked.cached div.outcome
    have sum := congrArg List.length (List.take_append_drop (degree c.exponent)
      (entries c epoch x (bottom c x height nodeX) (order c x (height+1) nodeX)))
    rw [List.length_append] at sum
    unfold peak Rise.cap
    omega
  refine ⟨_,dst,agenda,run.mono (by omega) (max_le le_rfl space),Or.inr (Or.inr ?_)⟩
  rw [back];exact both

theorem next_runs {prior_ : Leaf}
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word)
    (done : Rise.Finished c post b epoch prior_ fb source frame h before.heap w)
    (retained : EditableAt post b before.heap frame source (Split.inserted c epoch prior_) fb)
    (x : Leaf) (input : SideAt fb post.tag source i (.key (Key.named post.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=post.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree post.exponent:ℕ):ℝ))
    (positive : 0<degree post.exponent) :
    let old := Split.inserted c epoch prior_
    let own := mask before.heap frame.keys
    ∃height t ids layout_ remaining dst,
      Accessible post b own source old fb height t ids layout_ ∧
      Agenda post b own source old fb height t ids layout_ x remaining ∧
      probe.Runs (before.extend extra) dst (directTime N M post old x+3) (peak before post old x) ∧
      Receipt post b own frame source old fb height t ids layout_ x i w before extra remaining dst := by
  obtain ⟨height,t,ids,layout_,active⟩ := retained
  obtain ⟨eq,dis⟩ := extracted done.caller
  obtain ⟨remaining,dst,trace⟩ := probe_runs limit compareTime before extra eq dis done.archive done.stable
    active done.payload done.keys x input query atNode side degree_ positive
  exact ⟨_,_,_,_,remaining,dst,active,trace⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
