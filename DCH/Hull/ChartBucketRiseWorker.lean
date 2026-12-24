module

public import DCH.Hull.ChartBucketRiseReturn
public import DCH.Hull.ChartBucketRiseMounted
import Mathlib.Tactic

/-! Compose the splice, two resident publications, both registrations
and the return loads. Charge all work against the same symbolic repair. -/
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


def worker : Local := .seq 62 divide (.seq 62 link returnSide)
def price (c : Config) (epoch : Epoch) (x : Leaf) := 31000*keyTime c epoch x+66200
def cap (c : Config) (epoch : Epoch) (x : Leaf) := 30*keyTime c epoch x+100

structure Advanced (c post : Config) (m b : Fleet) (epoch : Epoch)
    (fb : Row) (source : Rows 6) (h k : Rows 6) : Prop where
  cont : Continuation c post source source fb
  retained : Retained c h k
  potential : post.potential b epoch≤c.potential m epoch
  active : ∀i,post.active i → c.active i ∨ i=epoch.tree.fresh ∨ i=epoch.tree.fresh+2
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem worker_runs (st : Stage c post epoch fb x z o a r u b source q)
    (guarded : Protected c post epoch fb x z o a r u b frame.keys)
    (free : Intact c z a u.heap q source frame)
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤z.2.arity)
    (root_ : epoch.tree.root=.live 1 z) (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : order c x 1 z≠.eq) (rate : post.exponent=c.exponent)
    (unused : ¬post.active (epoch.tree.fresh+2)) (reserve : ¬post.active epoch.tree.fresh)
    (earlier : z.1<epoch.tree.fresh)
    (tab : Table c h source fb z a) (finite : ∀i,c.active i → i<epoch.tree.fresh) :
    ∃dst P b' ev,worker.Runs u dst (price c epoch x) (u.size+cap c epoch x) ∧
      Published P b' epoch x fb source frame dst ev ∧
      ChildEdit.Mounted P b' (mask dst.heap frame.keys) source (Split.staged P epoch x) fb ∧
      Advanced post P b b' epoch fb source u.heap dst.heap := by
  have mem := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at mem
  have inside := Finset.union_subset (Payload.kept free.kept)
    (images_kept st.old.index.joint mem st.header st.safe)
  have tip (i) (hit : marker u.heap a.descriptor=some (.ptr i)) : i∉frame.keys∪images post b :=
    fun h => (Finset.mem_union.mp h).elim (free.tip i hit) (st.tip i hit)
  obtain ⟨v,l,k',j,p,d,hd,ol,nl,or_,nr,split_,made⟩ :=
    divide_runs st.prep st.contents guarded.wired inside ptr count rightCount positive full cached
  obtain ⟨t,P,b',names,go,ln⟩ := link_runs st made inside tip unused reserve earlier
  have proof : Installed c post P epoch fb x z o a r u v t b b' source q frame l k' j p d hd ol nl or_ nr names :=
    ⟨st,guarded,free,made,ln⟩
  obtain ⟨dst,close,eq,published⟩ :=
    proof.return_runs root_ cached fresh dec (dec ▸ miss) rate full positive
  have call := Routine.seq_runs 62 split_ (Routine.seq_runs 62 go close)
  refine ⟨dst,P,b',_,?_,published,?_,ln.continuation source,?_,ln.potential.le,?_,?_⟩
  · have len : (entries c epoch x z o).length=z.2.arity+1 := st.prep.length
    have budget := st.prep.budget
    have pre : r.pre.length≤z.2.arity := by
      have measure := st.prep.wired.length_eq.trans st.prep.length
      simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at measure
      omega
    have paid : (entries c epoch x z o).length≤keyTime c epoch x := entries_le (k:=0) root_ miss _
    obtain ⟨size,g⟩ := splitSize cached made.outcome
    have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (entries c epoch x z o))
    rw [List.length_append] at sum
    have vs := split_.output_size
    have ts := go.output_size
    apply call.mono
    · unfold price splitTime NavigationPublishSplit.work
      omega
    · unfold cap splitSpace NavigationPublishSplit.footprint
      unfold splitSpace NavigationPublishSplit.footprint at vs
      omega
  · rw [eq]
    exact ChildEdit.mounted proof tab finite root_ cached full positive fresh dec (dec ▸ miss) rate
  · rw [eq];exact proof.retained
  · intro i hi
    rw [ln.active] at hi
    tauto
  · intro i hi
    obtain ⟨one,two,_,three⟩ := ln.old _ hi
    exact ⟨one,two,three⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
