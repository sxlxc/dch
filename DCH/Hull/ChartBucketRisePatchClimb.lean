module

public import DCH.Hull.ChartBucketRisePatchLevels
import Mathlib.Tactic

/-! The complete no-split return path. The physical loop has constant peak heap usage, threads the exact sweep list, and pays each individual repair out of the corresponding symbolic path delta. -/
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


variable {final_ : Finset ℕ}

theorem ascending_runs
    (levels : Levels c P m fb h page x first n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack u)
    (flag : u.reg 55=flagWord (u.reg 56)) :
    ∃v new_ time,ascending.Runs u v time u.size ∧
      time+40*Carry.cost c x first j (n₀+1) origin≤40*Carry.cost c x first first (height+1) finalTree+1 ∧
      Forward c fb h page x first first height finalTree new_ final_ ∅ trash [] v ∧
      Returns c P m fb h page x trash n₀ origin updated changed_ remaining stack u height finalTree new_ final_ v ∧
      v.size=u.size ∧ ∀i : Fin 63,57 ≤ i → v.reg i=u.reg i := by
  induction levels generalizing u with
  | root =>
    have done : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,start_.pending.end_,start_.pending.zero,flagWord]
    exact ⟨u,updated,_,Routine.while_done (reg:=62) (body:=ascendBody) done,by omega,
      start_,.root,rfl,fun _ _ => rfl⟩
  | @up n parent j W R N fs height t final_ a f p A src_ panel rest ih =>
    have more : testStack.target u=some true := by
      simp [testStack,Comparison.target,flag,start_.pending.more,start_.pending.zero,flagWord]
    obtain ⟨v,call,next_,done⟩ := panel_runs j panel start_
    have go := Routine.seq_runs 62 call (markStack.sound 62 (markStack_exec next_.pending.zero)).1
    obtain ⟨z,new_,time,run,charge,out,trace,size,pass⟩ := ih next_.mark rfl
    have step_ := Routine.while_step more go run
    have delta := answer_clock start_.growth_ j page
    change _ ≤ 40*Carry.cost c x first j (n+1+1) parent at delta
    have flagCost : markStack.cost=2 := by decide
    have sz : (marked v).size=u.size := done.size
    refine ⟨z,new_,_,step_.mono le_rfl ?_,?_,out,.up panel done trace,size.trans sz,?_⟩
    · rw [done.size,sz];simp
    · omega
    · intro i hi
      obtain ⟨_,saved⟩ := done.carry
      have same : (marked v).reg i=v.reg i := by simp [marked,Store.put,show i≠55 by omega]
      exact (pass i hi).trans (same.trans (saved.saved i hi))

theorem climb_runs
    (levels : Levels c P m fb h page x first n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack u) :
    ∃v new_ time,climb.Runs u v time u.size ∧
      time+40*Carry.cost c x first j (n₀+1) origin≤40*Carry.cost c x first first (height+1) finalTree+4 ∧
      Forward c fb h page x first first height finalTree new_ final_ ∅ trash [] v ∧
      Returns c P m fb h page x trash n₀ origin updated changed_ remaining stack (marked u) height finalTree new_ final_ v ∧
      v.size=u.size ∧ ∀i : Fin 63,57 ≤ i → v.reg i=u.reg i := by
  obtain ⟨v,new_,time,run,charge,out,trace,size,pass⟩ := ascending_runs levels start_.mark rfl
  have combined := Routine.seq_runs 62 (markStack.sound 62 (markStack_exec start_.pending.zero)).1 run
  refine ⟨v,new_,_,combined.mono le_rfl (max_le le_rfl le_rfl),?_,out,trace,size,?_⟩
  · have flagCost : markStack.cost=2 := by decide
    omega
  · intro i hi
    rw [pass i hi]
    simp [marked,Store.put,show i≠55 by omega]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
