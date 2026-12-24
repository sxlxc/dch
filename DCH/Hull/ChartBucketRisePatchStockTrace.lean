module

public import DCH.Hull.ChartBucketRisePatchStockStable
import Mathlib.Tactic

/-! Lift parent republishing over the actual ascent loop, including the clean heap seen after the caller drains the path. -/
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

inductive Unwound (c : Config) (m : Fleet) (fb : Row) (k : Rows 6)
    (layout_ : ℕ→Layout) (x : Leaf) :
    (n : ℕ) → Tier (n+1) → Tier (n+1) → (height : ℕ) → Tier (height+1) → Tier (height+1) → Prop
  | root {n : ℕ} {t y : Tier (n+1)} :
      Unwound c m fb k layout_ x n t y n t y
  | up {n height : ℕ} {parent : Tier (n+2)} {z : Tier (n+1)} {t y : Tier (height+1)}
      (same : (Carry.child c x (n+1) parent).1=z.1)
      (active : Racked c m k fb n (updatedParent c x n parent z) (layout_ parent.1))
      (rest : Unwound c m fb k layout_ x (n+1) parent (updatedParent c x n parent z) height t y) :
      Unwound c m fb k layout_ x n (Carry.child c x (n+1) parent) z height t y

def Survives (c : Config) (m : Fleet) (fb : Row) (layout_ : ℕ→Layout) (x : Leaf)
    (n₀ : ℕ) (origin updated : Tier (n₀+1)) (remaining barrier : Finset ℕ)
    (h : Rows 6) (height : ℕ) (t y : Tier (height+1)) (after : Rows 6) :=
  ∀k,Preserves (mask after barrier) k → Pointers c h k ∧
    Preserves (mask h (remaining∪barrier)) k ∧ Unwound c m fb k layout_ x n₀ origin updated height t y

theorem Stock.observe
    (stock : Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h c.page x first j n₀ origin updated changed_
      (remaining∪excluded c m barrier) trash stack u)
    (flag : u.reg 55=flagWord (u.reg 56))
    (live : LivePages c)
    (outside : ∀i,c.active i → c.page i∉barrier) :
    ∃v new_ time peak_,ascending.Runs u v time peak_ ∧
      Forward c fb h c.page x first first height finalTree new_ final_ (∅∪excluded c m barrier) trash [] v ∧
      Survives c m fb layout_ x n₀ origin updated remaining barrier (clean u.heap trash)
        height finalTree new_ (clean v.heap trash) := by
  induction stock generalizing u with
  | root =>
    have done : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,start_.pending.end_,start_.pending.zero,flagWord]
    exact ⟨u,updated,_,_,Routine.while_done (reg:=62) (body:=ascendBody) done,start_,
      fun _ later => ⟨Pointers.finalize later outside,by simpa using later,.root⟩⟩
  | @up n parent j W R N fs height t final_ f p A src_ panel rest ih =>
    have more : testStack.target u=some true := by
      simp [testStack,Comparison.target,flag,start_.pending.more,start_.pending.zero,flagWord]
    obtain ⟨v,call,next_,done⟩ := panel_runs j panel.current start_
    have go := Routine.seq_runs 62 call (markStack.sound 62 (markStack_exec next_.pending.zero)).1
    obtain ⟨z,new_,time,peak_,run,out,observe⟩ := ih next_.mark rfl
    refine ⟨z,new_,_,_,Routine.while_step more go run,out,?_⟩
    intro k later
    obtain ⟨ptr,after_,walk⟩ := observe k later
    exact ⟨(panel.pointers start_ done live).follow ptr,panel.through done.effect after_,
      .up start_.same (panel.racked start_ done after_) walk⟩

theorem Forward.shrink {B : Finset ℕ}
    (start_ : Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack u)
    (small : B⊆remaining) :
    Forward c fb h page x first j n₀ origin updated changed_ B trash stack u :=
  ⟨start_.growth_,start_.same,start_.page_,start_.effect,start_.pending,
    Carry.to_slot (start_.ready.mono (Patch.loosen _ small))⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
