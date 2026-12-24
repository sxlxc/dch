module

public import DCH.Hull.ChartBucketRiseUpper
import Mathlib.Tactic

/-! Move both operational child directories to the final address map.
The two newly registered addresses are disjoint from every prior
terminal, so no earlier child entry changes its meaning. -/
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

def Children (c : Config) (h : Rows 6) (fb : Row) (z : Parent) (f : Named→ℕ) :=
  ∀e∈PageCollectMachine.items (store c z).dir,∃y,e=PairPage.item c y ∧ Seat c h fb y (f e.data)

def Back (c : Config) (h : Rows 6) (i : ℕ) :=
  ∃row,h.lookup (c.page i)=some row ∧ row 4=.ptr (c.registry.nodes.address (.head i))


namespace Linked
variable {names : Names}
    (ln : Linked c post m b src dst epoch z l k' p hd hd' f fb A names)
include ln


theorem tag : post.tag=c.tag := ln.top.new_.growth.tag.trans ln.add.growth.tag

theorem seat (old : Seat c h fb y i) : Seat post h fb y i :=
  ln.top.new_.growth.seat (ln.add.growth.seat old (fun _ _ rd => rd)) (fun _ _ rd => rd)

theorem lower {x : Parent} {base : ℕ}
    (data : Operand c (mask dst.heap A) fb f (pointers c epoch p) (branch c x) base i)
    (location : pointers c epoch p (branch c x)=post.page x.1)
    (owner : base=(b (post.page x.1)).header)
    (back : Back post (mask dst.heap A) x.1)
    (children : Children c (mask dst.heap A) fb x f) :
    ∃s hi,ResidentRoot post b (mask dst.heap A) fb x f s i hi := by
  obtain ⟨⟨rt,⟨row,read,ptr⟩,raw⟩,⟨s,hi,head,nav⟩,_⟩ := data
  obtain ⟨page,rd,arg⟩ := back
  rw [location] at read
  obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data rd))
  have same : store post x=store c x := by simp only [store,tree,ln.tag]
  have names (e) (he : e∈PageCollectMachine.items (store c x).dir) :
      Locate.addr post 0 e.data=Locate.addr c 0 e.data := by
    obtain ⟨y,rfl,res⟩ := children e he
    exact (ln.old _ res.live).2.1
  refine ⟨s,hi,?_,?_,?_,?_⟩
  · rw [same]
    exact ⟨page,rt,rd,ptr,arg,ordinary_names names raw⟩
  · rw [same,ln.tag]
    exact side_names names nav
  · rw [←owner]
    exact head
  · rw [same]
    intro e he
    obtain ⟨y,eq,res⟩ := children _ he
    exact ⟨y,eq.trans (by simp only [PairPage.item,PairPage.name,ln.tag]),ln.seat res⟩

theorem extend {i} (back : Back c src.heap i) (live : c.active i) (safe : c.page i∉A) :
    Back post (mask dst.heap A) i := by
  obtain ⟨_,rd,arg⟩ := back
  obtain ⟨_,addr,_,same⟩ := ln.old i live
  have ne : c.page i≠p := fun eq => ln.add.slot.new (eq ▸ ln.add.before.joint.allocated _ live)
  unfold Back
  rw [addr,lookup_mask _ safe,same]
  exact ⟨_,ln.top.save _ _ ((ln.add.same _ (Finmap.mem_of_lookup_eq_some rd) ne).trans rd),arg⟩

theorem backRight (safe : p∉A) :
    Back post (mask dst.heap A) (epoch.tree.fresh+2) := by
  unfold Back
  rw [ln.sibling.1,lookup_mask _ safe]
  exact ln.rightBack

end Linked
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
