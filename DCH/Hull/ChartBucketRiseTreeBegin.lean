module

public import DCH.Hull.ChartBucketRiseTreeLoad
import Mathlib.Tactic

/-! Recover the writable page and all outstanding ancestors directly from the
native search. Every protected row, including the temporary search stack,
is outside the working area used by the subsequent splice. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}

variable {before inter : Seek.Full} {final_ : Up.Wide} {extra : Fin 16→Word} {N M : ℕ}
local notation "ξ" => NavigationRoute.port


theorem Loaded.inside (st : Loaded c post epoch fb x z o a r u b source q frame) :
    frame.keys∪images post b ⊆ (a.kept (c.page z.1) u.heap).keys := by
  have mem := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at mem
  exact Finset.union_subset (Payload.kept st.frame_.kept)
    (images_kept st.old.index.joint mem st.reserved.physical.header st.reserved.private_)

structure Begun (c post : Config) (m b : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf)
    (i : ℕ) (before mid afterW : Seek.Full) (extra : Fin 16→Word) (u : Split.Log.Mem)
    (r : Splice) (q : Rows 6) : Prop where
  size : u.size≤before.size+12+count c x (height+1) t
  returned : Up.Returned c x height t (Up.take afterW extra) u
  reached : Arrived c (height+1) t x i before mid
  entered : Entered c epoch fb (frozen c m mid.heap) m height t x i before afterW post b q
  stage : let z := bottom c x height t
    Loaded c post epoch fb x z (order c x (height+1) t) (layout_ z.1) r u b source q (mask mid.heap own.keys)
  external : Preserves frame (mask mid.heap own.keys)
  checked : Checked c epoch (bottom c x height t)
  writable : let z := bottom c x height t
    Writable c m own source fb z (layout_ z.1)
  enrolled : ∃l,Allocated c epoch fb (frozen c m mid.heap) m x
    (site c x (bottom c x height t)).entry.data l i (order c x (height+1) t)
    (Seek.small mid) (Seek.small afterW) post b q
  stored : Up.SearchStack c x height t before mid afterW extra u
  stack : let z := bottom c x height t
    ∃next rest,Path c m own source epoch fb ids layout_ x 0 z next rest height t ∧
      Popped (Locate.addr c) (onEntry (Up.take afterW extra)) u (degree c.exponent) (Up.call c x z) rest

def Exact (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf)
    (w : Word) (dst : Up.Wide) :=
  order c x (height+1) t=.eq ∧ dst.heap=own ∪ frame ∧
    Archive c own m (Split.inserted c epoch x) (frozen c m own) fb ∧
    Stream.Stable c own m (Split.inserted c epoch x) fb w ∧
    Hierarchy c m own source (Split.inserted c epoch x) fb height t ids layout_ ∧
    c.potential m (Split.inserted c epoch x)=c.potential m epoch

theorem begin_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst,Execution (before.extend extra) dst (Seek.bound N M c epoch x+196)
      (before.size+12+keyTime c epoch x) (order c x (height+1) nodeX=.eq) ∧
      (Exact c m own frame source epoch fb height nodeX ids layout_ x w dst ∨
        ∃post b mid afterW r q,Begun c post m b own frame source epoch fb height nodeX ids layout_ x i
          before mid afterW extra (RegisterMap.gather Up.mapRegs dst) r q) := by
  obtain ⟨dst,go,done⟩ := select_runs limit compareTime before extra eq old stable state keys x input
    query atNode side degree_
  refine ⟨dst,go,?_⟩
  rcases done with hit|⟨mid,afterW,post,b,q,len,entry,⟨l,found,made⟩,stored,back⟩
  · exact Or.inl hit
  obtain ⟨next,rest,frames_,ck,tab,up⟩ := path state x
  obtain ⟨tail,eq_,popped⟩ := back.stack
  obtain rfl := (List.cons.inj (eq_.symm.trans frames_)).2
  have keep : Preserves own mid.heap := by
    intro j row rd
    apply found.before
    rw [eq];exact First.retain _ _ _ _ rd
  have free : Preserves frame (mask mid.heap own.keys) := by
    intro j row rd
    have off : j∉own.keys := fun hit => dis _ hit (Finmap.mem_of_lookup_eq_some rd)
    rw [lookup_mask _ off]
    apply found.before
    rw [eq];exact First.recover dis _ _ rd
  obtain ⟨union_,apart⟩ := extracted keep
  have union : (Seek.small mid).heap=own ∪ mask mid.heap own.keys :=
    union_.trans (Finmap.union_comm_of_disjoint apart)
  rw [back.focus] at made
  have unused : ¬c.active (epoch.tree.fresh+1) := fun bad => by have := state.limit _ bad;omega
  let u := RegisterMap.gather Up.mapRegs dst
  have low (j : Fin 47) (hj : j≤2) : u.reg (Fin.castAdd 16 j)=(Seek.small afterW).reg j := by
    rw [show u.reg (Fin.castAdd 16 j)=_ from back.keep (Fin.castAdd 16 j) hj,Up.take_reg]
    rfl
  obtain ⟨r,st⟩ := load tab old state.public_ keys labels union apart.symm made unused input back.heap low
  have size : u.size=afterW.size := congrArg (fun h => h.keys.card) back.heap
  exact Or.inr ⟨post,b,mid,afterW,r,q,size.le.trans len,back,found,entry,st,free,ck,tab,⟨l,made⟩,stored,next,_,up,popped⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
