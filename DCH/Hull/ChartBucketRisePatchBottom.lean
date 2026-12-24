module

public import DCH.Hull.ChartBucketRisePatchGuard
import Mathlib.Tactic

/-! Connect the actual fit routine and the singleton operand to the symbolic growWrites result. The two safety proofs concern the same run and the same post-store. -/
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

structure SmallFix (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent) (o : Ordering)
    (a : Layout) (r : Splice) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (A B : Finset ℕ) (l : Side) : Prop where
  room : z.2.arity<2*degree c.exponent
  saved : ∀j : Fin 63,49≤j.val → v.reg j=u.reg j
  made : ∃j ord nav side lo hi root,One c post epoch fb x z o a r u v slot A l j ord nav side lo hi root
  bound : Bounds id (Carry.slot (region v.heap B)) fb c.tag (region v.heap B) (key c c.page 1 (z.1,l))

theorem SmallFix.fixed {B : Finset ℕ}
    (small_ : SmallFix c post epoch fb x z o a r u v slot A B l) :
    Fixed c post epoch fb x z o a r u v slot A := ⟨small_.saved,Or.inl ⟨small_.room,l,small_.made⟩⟩

theorem small_runs {B : Finset ℕ} {r' : Splice} {fs : List Record}
    (st : Loaded c post epoch fb x z o a r u b source q frame)
    (prepared : Prepared c post epoch fb x z o a r' u)
    (guard_ : Guard c post epoch fb x z o a r' u B)
    (top : Popped (Locate.addr c) src u (degree c.exponent) (Up.call c x z) fs)
    (room : z.2.arity<2*degree c.exponent) (cached : Cached epoch.tree.extents 1 z)
    (paid : (entries c epoch x z o).length≤keyTime c epoch x) :
    ∃v l,Up.fit.Runs u v (Rise.price c epoch x) (u.size+Rise.cap c epoch x) ∧
      SmallFix c post epoch fb x z o a r u v (b (c.page z.1)) (frame.keys∪images post b) B l := by
  have ptr : u.reg 45=.ptr (c.page z.1) := top.page
  have arity : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ) := top.arity
  have len : (entries c epoch x z o).length=z.2.arity+1 := st.prep.length
  have budget := st.prep.budget
  have pre : r.pre.length≤z.2.arity := by
    have measure := st.prep.wired.length_eq.trans st.prep.length
    simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at measure
    omega
  obtain ⟨v,l,j,ord,nav,side,L,H,R,eq,length,packed_,run,built⟩ :=
    splice_runs st.prep ptr arity _ st.reserved.physical.contents room cached
  have visible := shield_splice st.prep ptr arity packed_ st.wired st.inside run
  have bound := splice_operand prepared guard_ ptr arity packed_ run
  rw [st.g.tag] at bound
  have size := fitSize cached eq
  refine ⟨v,l,run.mono ?_ ?_,room,fun j hj => untouched (K:=16) (R:=47) run j (by omega),
    ⟨j,ord,nav,side,L,H,R,eq,length,packed_,built,visible.1,visible.2⟩,bound⟩
  · unfold Rise.price fitTime;omega
  · unfold Rise.cap fitSpace;omega

theorem SmallFix.symbolic {B : Finset ℕ}
    (small_ : SmallFix c post epoch fb x z o a r u v slot A B l)
    (dec : order c x 1 z=o) (miss : o≠.eq) (next : ℕ) :
    growth c x epoch.tree.fresh next 1 z=⟨.one (z.1,l),[],epoch.tree.fresh+2⟩ := by
  obtain ⟨_,_,_,_,_,_,_,built⟩ := small_.made
  unfold Carry.growth Carry.grow
  rw [local_batch (epoch:=epoch) next dec miss,built.outcome]
  rfl

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
