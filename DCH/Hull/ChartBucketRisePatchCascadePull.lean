module

public import DCH.Hull.ChartBucketRisePatchCascadeWires
import Mathlib.Tactic

/-! Pop a parent from the protected search path, restore the arity and degree, and prepare both child descriptors. -/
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


def pull : Split.Log.Code := ops [
    .read 56 0 45,.read 56 1 40,.read 56 3 56,.assignment (.copy 1 0),.assignment (.copy 58 26),
    .assignment (.constant 1 41),.assignment (.arithmetic .add 40 41 40),
    .assignment (.arithmetic .sub 40 26 48),.assignment (.arithmetic .add 26 26 41)]

theorem pull_runs
    (pending : Suspended c u trash (Carry.frame c x (height+1) parent::stack))
    (lo : u.reg 1=.ptr d) (hi : u.reg 2=.ptr de)
    (degree_ : u.reg 58=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃v,(pull.code 62).Runs u v 18 u.size ∧ v.heap=u.heap ∧ Suspended c v trash stack ∧
      Args v (degree c.exponent) (c.page parent.1) parent.2.arity d de ∧
      ∀i : Fin 63,57≤ i.val → v.reg i=u.reg i := by
  have frames := pending.raw
  generalize eq : u.reg 56=ptr at frames
  cases frames with
  | @cons _ j _ _ cursor tail R₀ _ rd raw off rest =>
    obtain ⟨row,hit,fields⟩ := LeafPage.Numeric.physical rd
    let r := c.page parent.1
    let n := parent.2.arity
    let g := degree c.exponent
    have pg : row 0=.ptr r := congrFun fields 0
    have arity : row 1=.scalar (n:ℝ) := congrFun fields 1
    have next : row 3=tail := congrFun fields 3
    let a := ((((u.put 45 (.ptr r)).put 40 (.scalar (n:ℝ))).put 56 tail).put 0 (.ptr d)).put 26 (.scalar (g:ℝ))
    let b := (a.put 41 (.scalar 1)).put 40 (.scalar ((n:ℝ)+1))
    let v := (b.put 48 (.scalar ((n:ℝ)+1-g))).put 41 (.scalar ((g:ℝ)+g))
    have exec : pull.exec u=some v := by
      simp [pull,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
        eq,hit,pg,arity,next,degree_,lo,v,b,a,g]
    have saved (i : Fin 63) (large : 57≤ i.val) : v.reg i=u.reg i := by
      simp [v,b,a,Store.put,show i≠0 by omega,show i≠26 by omega,show i≠45 by omega,
        show i≠40 by omega,show i≠56 by omega,show i≠41 by omega,show i≠48 by omega]
    have count : v.reg 40=.scalar ((n+1:ℕ):ℝ) := by simp [v,b,Store.put]
    have twice : v.reg 41=.scalar ((2*g:ℕ):ℝ) := by simp [v,Store.put,two_mul]
    refine ⟨v,(pull.sound 62 exec).1.mono (by decide) le_rfl,rfl,⟨?_,pending.cleanup,
      (saved 60 (by decide)).trans pending.head,(saved 61 (by decide)).trans pending.zero⟩,
      ⟨?_,?_,?_,?_,?_,count,?_,?_⟩,saved⟩
    · rw [show v.reg 56=tail by simp [v,b,a,Store.put]]
      exact rest.shift (fun _ _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)) (fun _ _ _ => rfl)
    · simp [v,b,a,Store.put,r]
    · simp [v,b,a,Store.put]
    · simpa [v,b,a,Store.put] using lo
    · simpa [v,b,a,Store.put] using hi
    · simp [v,b,a,g,Store.put]
    · intro ge
      have le : g≤n+1 := by unfold g n;omega
      change v.reg 48=.scalar ((n+1-g:ℕ):ℝ)
      simp [v,Store.put,Nat.cast_sub le]
    · change Up.check.target v=some (decide (2*g≤n))
      simp only [Up.check,Comparison.target,twice,count]
      simp;norm_cast;omega

theorem resume {s t : Split.Log.Mem}
    (old : Suspended c s trash stack) (same : ∀i∈trash,t.heap.lookup i=s.heap.lookup i)
    (reg : ∀i : Fin 63,56≤ i.val → t.reg i=s.reg i) :
    Suspended c t trash stack := by
  refine ⟨?_,NavigationRetirement.Managed.move old.cleanup same,
    (reg 60 (by decide)).trans old.head,(reg 61 (by decide)).trans old.zero⟩
  rw [reg 56 (by decide)]
  apply old.raw.shift
  · intro i hi active
    rw [Arena.project_keys] at hi
    exact Finset.mem_sdiff.mpr ⟨hi,(Finset.mem_sdiff.mp active).2⟩
  · intro i hi off
    rw [Arena.project_keys] at hi
    have mem : i∈trash := List.mem_toFinset.mp (Classical.byContradiction fun no => off (Finset.mem_sdiff.mpr ⟨hi,no⟩))
    rw [Arena.project_lookup,Arena.project_lookup,same _ mem]

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
