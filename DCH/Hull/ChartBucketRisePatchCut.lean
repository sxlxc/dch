module

public import DCH.Hull.ChartBucketRisePatchUsable
import Mathlib.Tactic

/-! The actual overflowing bottom repair supplies two protected references for the parent. -/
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


structure Cut (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (A B : Finset ℕ) (l k' : Side) (p d : ℕ) : Prop where
  fixed_ : Fixed c post epoch fb x z o a r u v slot A
  full : 2*degree c.exponent≤z.2.arity
  made : ∃r' j hd ord nav ord' nav',
    Divided c post epoch fb x z o a r' u v slot B l k' j p d hd ord nav ord' nav'
  low : Bounds id (Carry.slot (region v.heap B)) fb c.tag (region v.heap B) (key c c.page 1 (z.1,l))
  high : Bounds id (Carry.slot (region v.heap B)) fb c.tag (region v.heap B)
    (key c (Function.update c.page (epoch.tree.fresh+2) p) 1 (epoch.tree.fresh+2,k'))

theorem cut_runs {B : Finset ℕ} {r' : Splice} {fs : List Record}
    (st : Loaded c post epoch fb x z o a r u b source q frame)
    (prepared : Prepared c post epoch fb x z o a r' u)
    (guard_ : Guard c post epoch fb x z o a r' u B)
    (top : Popped (Locate.addr c) src u (degree c.exponent) (Up.call c x z) fs)
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤z.2.arity)
    (cached : Cached epoch.tree.extents 1 z)
    (paid : (entries c epoch x z o).length≤keyTime c epoch x) :
    ∃v l k' p d,Rise.divide.Runs u v (Rise.price c epoch x) (u.size+Rise.cap c epoch x) ∧
      Cut c post epoch fb x z o a r u v (b (c.page z.1)) (frame.keys∪images post b) B l k' p d := by
  obtain ⟨v,l,k',j,p,d,hd,ol,nl,or_,nr,run,made⟩ := divide_runs prepared
    st.reserved.physical.contents guard_.wired guard_.safe top.page top.degree (top.right full)
    positive full cached
  have test : Up.check.target u=some (decide (2*degree c.exponent≤z.2.arity)) := top.full
  rw [decide_eq_true full] at test
  have call := Routine.branch_runs (P:=Rise.divide) (Q:=Up.fit) test run
  obtain ⟨v',call',actual⟩ := fix_runs st top positive cached paid
  obtain rfl := PairPage.identical call call'
  obtain ⟨safeL,safeR⟩ := made.safe guard_.safe
  have twins := made.twins
  obtain ⟨_,_,_,_,_,low⟩ := Rise.operand twins.left twins.lview twins.lkey safeL
    (fun i hit => guard_.tip i (made.mark.symm.trans hit)) id (c.page z.1) rfl
  obtain ⟨_,_,_,_,_,high⟩ := Rise.operand twins.right twins.rview twins.rkey safeR
    (fun i hit mem => (twins.fresh i hit).1 (guard_.safe mem)) id p rfl
  rw [mask_project,namedSide,Carry.datum_eq,st.g.tag] at low high
  refine ⟨v,l,k',p,d,?_,actual,full,⟨r',j,hd,ol,nl,or_,nr,made⟩,Carry.to_slot low,?_⟩
  · have len : (entries c epoch x z o).length=z.2.arity+1 := prepared.length
    have budget := prepared.budget
    have pre : r'.pre.length≤z.2.arity := by
      have measure := prepared.wired.length_eq.trans prepared.length
      simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at measure
      omega
    obtain ⟨size,g⟩ := splitSize cached made.outcome
    have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (entries c epoch x z o))
    rw [List.length_append] at sum
    refine run.mono ?_ ?_
    · unfold Rise.price splitTime NavigationPublishSplit.work;omega
    · unfold Rise.cap splitSpace NavigationPublishSplit.footprint;omega
  · rw [Carry.key_node,Function.update_self]
    exact Carry.to_slot high

theorem Cut.symbolic {B : Finset ℕ}
    (cut_ : Cut c post epoch fb x z o a r u v slot A B l k' p d)
    (dec : order c x 1 z=o) (miss : o≠.eq) (next : ℕ) :
    growth c x epoch.tree.fresh next 1 z=
      ⟨.two (z.1,l) (epoch.tree.fresh+2,k'),
        [⟨z.1,epoch.tree.fresh+2,next,l.dir.high,k'.dir.low,1⟩],epoch.tree.fresh+3⟩ := by
  obtain ⟨_,_,_,_,_,_,_,divided⟩ := cut_.made
  unfold Carry.growth Carry.grow
  rw [local_batch (epoch:=epoch) next dec miss,divided.outcome]
  rfl

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
