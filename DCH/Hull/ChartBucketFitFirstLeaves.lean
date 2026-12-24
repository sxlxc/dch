module

public import DCH.Hull.ChartBucketFitFirstVisible
import Mathlib.Tactic

/-! The first two terminal leaves are readable independently of the
caller frame. The only earlier addresses required are those of the
key records, kept in the supplied source. -/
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


namespace Shield
variable {leaf : Registry.Native.Mem} {xx : Child}

theorem leaf_seat (old : Archive c s.heap m epoch q fb)
    (unused : ¬c.active epoch.tree.fresh)
    (arg : s.reg 1=.ptr i)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (keep : Preserves source q) (dis : ∀i∈source.keys,i∉A) (live : A⊆q.keys)
    (run : First.single.Runs s (First.returned s leaf) 147 (s.size+11))
    (made : First.LeafDone c epoch x q fb (First.lowRegs s) leaf m post b q') :
    ∃l,Seat post (mask leaf.heap A) fb (epoch.tree.fresh,x) l := by
  obtain ⟨z,r,proof,reg,supported⟩ := supported_runs (First.lowRegs s) old unused
    (show (First.lowRegs s).reg 1=.ptr i from arg) (input.mono keep)
  have lifted := LeafPage.program.bank_runs (s.extra (R:=14) (K:=33)) proof
  unfold First.lowRegs at lifted
  rw [Store.extend_base] at lifted
  have same := PairPage.identical run lifted
  have heap : leaf.heap=z.heap := by have eq := congrArg Store.heap same;exact eq
  have node : leaf.reg 0=z.reg 0 := by
    have eq := congrArg (fun y => y.reg (Fin.castAdd 33 0)) same
    simp only [First.returned,Store.extend,Fin.addCases_left] at eq
    exact eq
  have id_ : post.page epoch.tree.fresh=r :=
    Word.ptr.inj ((made.root.trans made.nonempty.choose_spec.1).symm.trans (node.trans reg))
  obtain ⟨_,seat⟩ := First.seat made
  obtain ⟨row,rd,tip,link⟩ := seat.page
  have active := made.archive.index.joint.allocated _ seat.live
  have off : post.page epoch.tree.fresh∉A := fun mem => Finset.disjoint_left.mp made.archive.apart
    (Payload.kept made.reads (live mem)) (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,active,Finset.mem_insert_self ..⟩))
  obtain ⟨l,ok⟩ := supported
  refine ⟨l,seat.live,⟨row,(lookup_mask _ off).trans rd,tip,link⟩,?_⟩
  change LeafPage.Available post.tag fb (mask leaf.heap A) x (post.page epoch.tree.fresh) l
  rw [id_,made.tag]
  apply ok source _ keep input
  · exact fun j row hit => (lookup_mask _ (dis j (Finmap.mem_of_lookup_eq_some hit))).trans
      (made.before _ _ (old.reads _ _ (keep _ _ hit)))
  · intro j hj
    rw [lookup_mask _ (show j∉A from fun h => hj (Payload.kept old.reads (live h))),heap]

theorem kept_leaf (v : First.LeafDone c epoch x q fb (First.lowRegs s) leaf m post b q')
    (old : Seat c (mask s.heap A) fb xx j) : Seat post (mask leaf.heap A) fb xx j := by
  obtain ⟨live,⟨row,rd,tip,back⟩,use⟩ := old.mono (NavigationSpliceRepack.hide v.before A.toList)
  refine ⟨(v.active _).mpr (Or.inr live),?_,?_⟩
  · rw [v.address _ live,v.heads _ live];exact ⟨row,rd,tip,back⟩
  · rw [v.tag,v.address _ live];exact use

end Shield

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
