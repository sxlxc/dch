module

public import DCH.Hull.ChartBucketRiseTreeBank
public import DCH.Hull.ChartBucketRiseReport
import Mathlib.Tactic

/-! Both native repairs on the actual bottom page, with the split decision
made by the popped arity. Bound the complete descriptor walk, retires,
allocations, and both directory builds by this insertion's symbolic cost. -/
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

def fix : Local := .branch Up.check Rise.divide Up.fit

structure One (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (A : Finset ℕ) (l : Side) (j : ℕ) (ord nav : List ℕ) (side left right root : ℕ) : Prop where
  outcome : fixed c epoch x z o=.one l
  size : l.arity=z.2.arity+1
  pack : (namedSide c l)=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o)
    (entries c epoch x z o) (z.2.arity+1)).ret
  made : Built c post epoch fb z a r l u v slot j ord nav side left right root
  visible : Shield.Visible (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1)
    a.header (namedSide c l) A
  mark : marker v.heap a.descriptor=marker u.heap a.descriptor

structure Fixed (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (A : Finset ℕ) : Prop where
  saved : ∀j : Fin 63,49≤j.val → v.reg j=u.reg j
  result : (z.2.arity<2*degree c.exponent ∧ ∃l j ord nav side left right root,
      One c post epoch fb x z o a r u v slot A l j ord nav side left right root) ∨
    (2*degree c.exponent≤z.2.arity ∧ ∃l h j p d hd ol nl or_ nr,
      Divided c post epoch fb x z o a r u v slot A l h j p d hd ol nl or_ nr)

theorem fix_runs {fs : List Record}
    (st : Loaded c post epoch fb x z o a r u b source q frame)
    (top : Popped (Locate.addr c) src u (degree c.exponent) (Up.call c x z) fs)
    (positive : 0<degree c.exponent) (cached : Cached epoch.tree.extents 1 z)
    (paid : (entries c epoch x z o).length≤keyTime c epoch x) :
    ∃v,fix.Runs u v (Rise.price c epoch x) (u.size+Rise.cap c epoch x) ∧
      Fixed c post epoch fb x z o a r u v (b (c.page z.1)) (frame.keys∪images post b) := by
  have test : Up.check.target u=some (decide (2*degree c.exponent≤z.2.arity)) := top.full
  have ptr : u.reg 45=.ptr (c.page z.1) := top.page
  have arity : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ) := top.arity
  have len : (entries c epoch x z o).length=z.2.arity+1 := st.prep.length
  have budget := st.prep.budget
  have pre : r.pre.length≤z.2.arity := by
    have measure := st.prep.wired.length_eq.trans st.prep.length
    simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at measure
    omega
  by_cases full : 2*degree c.exponent≤z.2.arity
  · rw [decide_eq_true full] at test
    obtain ⟨v,l,h,j,p,d,hd,ol,nl,or_,nr,run,made⟩ := divide_runs st.prep
      st.reserved.physical.contents st.wired st.inside ptr top.degree (top.right full) positive full cached
    have call := Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run
    obtain ⟨size,g⟩ := splitSize cached made.outcome
    have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (entries c epoch x z o))
    rw [List.length_append] at sum
    refine ⟨v,call.mono ?_ ?_,untouched (K:=14) (R:=49) run,
      Or.inr ⟨full,l,h,j,p,d,hd,ol,nl,or_,nr,made⟩⟩
    · unfold Rise.price splitTime NavigationPublishSplit.work;omega
    · unfold Rise.cap splitSpace NavigationPublishSplit.footprint;omega
  rw [decide_eq_false full] at test
  have room := Nat.lt_of_not_ge full
  obtain ⟨v,l,j,ord,nav,side,L,H,R,eq,length,packed_,run,built⟩ :=
    splice_runs st.prep ptr arity _ st.reserved.physical.contents room cached
  have visible := shield_splice st.prep ptr arity packed_ st.wired st.inside run
  have call := Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run
  have size := fitSize cached eq
  refine ⟨v,call.mono ?_ ?_,fun j hj => untouched (K:=16) (R:=47) run j (by omega),
    Or.inl ⟨room,l,j,ord,nav,side,L,H,R,eq,length,packed_,built,visible.1,visible.2⟩⟩
  · unfold Rise.price fitTime;omega
  · unfold Rise.cap fitSpace;omega

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
