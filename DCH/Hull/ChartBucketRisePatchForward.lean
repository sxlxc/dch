module

public import DCH.Hull.ChartBucketRisePatchPanel
import Mathlib.Tactic

/-! A successful return makes the changed page itself a valid operand at the next height. Off-path original tips are preserved by the smaller footprint proved at publication. -/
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


def raised (W A : Finset ℕ) (f : Shell) := W ∪ (A∪f.mutable)

structure Forward (c : Config) (fb : Row) (h : Rows 6) (page : ℕ→ℕ) (x : Leaf)
    (first j height : ℕ) (old updated : Tier (height+1)) (changed_ remaining : Finset ℕ)
    (trash : List ℕ) (stack : List Record) (s : Split.Log.Mem) : Prop where
  growth_ : (growth c x first j (height+1) old).result=.one updated
  same : old.1=updated.1
  page_ : s.reg 45=.ptr (page updated.1)
  effect : Mutation h (clean s.heap trash) changed_
  pending : Suspended c s trash stack
  ready : NavigationBuildMachine.Bounds id (Carry.slot (region (clean s.heap trash) remaining))
    fb c.tag (region (clean s.heap trash) remaining) (key c page (height+1) updated)

theorem Forward.advance {j : ℕ}
    (panel : Panel c P m fb h page x height parent a f_ pin_ A src_ changed_ remaining above)
    (start_ : Forward c fb h page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ remaining trash (Carry.frame c x (height+1) parent::stack) u)
    (done : PublishedOne c P m fb u v trash stack page x height parent a f_ pin_ A
      (Carry.slot (region (clean u.heap trash) remaining)) (region (clean u.heap trash) remaining)
      (key c page (height+1) child_)) :
    Forward c fb h page x first j (height+1) parent (updatedParent c x height parent child_)
      (raised changed_ A f_) above trash stack v := by
  obtain ⟨new_,active,_,_⟩ := done.output
  have kept : Kept (region (clean u.heap trash) remaining) (region (clean v.heap trash) above) := by
    have through := Patch.loosen (Arena.project (clean v.heap trash)) panel.future
    intro i row rd
    apply through
    rw [region,mask_lookup] at rd
    split at rd
    · contradiction
    rename_i absent
    have off : i∉A∪f_.mutable := by
      intro hit
      apply absent
      apply panel.room
      exact (Finset.mem_union.mp hit).elim (Finset.mem_union_right _) (fun hi =>
        Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    simp only [Arena.project_lookup] at rd
    rw [mask_lookup,ite_eq_right absent,Arena.project_lookup,done.effect.outside _ off]
    exact rd
  have fixed (i) (hi : i∈f_.region∪A) :
      (region (clean v.heap trash) above).lookup i=(view v.heap trash).lookup i := by
    rw [region,mask_lookup,ite_eq_right (Finset.disjoint_left.mp panel.apart hi)]
    rfl
  have out := active.move fixed kept
  obtain ⟨tail,carry_⟩ := done.carry
  refine ⟨?_,rfl,?_,start_.effect.next done.effect,done.swept,?_⟩
  · rw [growth_one start_.growth_]
  · exact carry_.page.trans (congrArg Word.ptr panel.resident)
  · have fresh := out.bounds (slots:=fun _ => f_.low) rfl
    have summary := Carry.to_slot fresh
    rw [namedStore,Carry.datum_eq,panel.resident] at summary
    exact summary

theorem panel_runs (j : ℕ)
    (panel : Panel c P m fb h page x height parent a f_ pin_ A src_ changed_ remaining above)
    (start_ : Forward c fb h page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ remaining trash (Carry.frame c x (height+1) parent::stack) u) :
    ∃v,hop.Runs u v (costOne c page x height parent (key c page (height+1) child_)) u.size ∧
      Forward c fb h page x first j (height+1) parent (updatedParent c x height parent child_)
        (raised changed_ A f_) above trash stack v ∧
      PublishedOne c P m fb u v trash stack page x height parent a f_ pin_ A
        (Carry.slot (region (clean u.heap trash) remaining)) (region (clean u.heap trash) remaining)
        (key c page (height+1) child_) := by
  have same : (namedFocus c page x (height+1) parent).entry.data=(key c page (height+1) child_).data :=
    congrArg page start_.same
  have armed := panel.attach start_.effect same start_.ready
  obtain ⟨v,call,done⟩ := attached_runs u armed start_.pending start_.page_
  exact ⟨v,call,start_.advance panel done,done⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
