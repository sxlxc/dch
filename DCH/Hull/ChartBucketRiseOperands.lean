module

public import DCH.Hull.ChartBucketRiseNames
import Mathlib.Tactic

/-! The physical addresses of both operand pages are fixed by the
preceding split. The parent can be built before or after registration. -/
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

abbrev Branch := Sentinels.Symbolic.RecordKeys.Tree 1
def branch (c : Config) (z : Parent) : Branch := tree c 1 z
def entry (node : Branch) := PageResidentMachine.item node node.2.dir
def pointers (c : Config) (epoch : Epoch) (p : ℕ) : Branch→ℕ :=
  fun y => Function.update c.page (epoch.tree.fresh+2) p y.1
def offsets (z : Parent) (l r : ℕ) : Branch→ℕ :=
  fun y => if y.1=z.1 then l else r
variable {id_ : Branch→ℕ} {node : Branch}


structure Operand (c : Config) (h : Rows 6) (fb : Row) (f : Named→ℕ)
    (id_ : Branch→ℕ) (node : Branch) (hd lo : ℕ) : Prop where
  pointer : ∃rt,Held (Arena.project h) (id_ node) 0 (.ptr rt) ∧
    Shield.Ordinary (Locate.addr c 0) (Arena.project h) node.2 rt
  nav : ∃side hi,Held (Arena.project h) hd 3 (.ptr side) ∧
    NavigationSidecar.At (Locate.addr c 0) f fb c.tag (Arena.project h) node.2 side lo hi
  bound : NavigationBuildMachine.Bounds id_ (fun _ => lo) fb c.tag (Arena.project h) (entry node)

theorem Operand.move (old : Operand c h fb f id_ node hd i)
    (keep : PageEditMachine.Kept (Arena.project h) (Arena.project k)) :
    Operand c k fb f id_ node hd i := by
  obtain ⟨⟨rt,ptr,num⟩,⟨side,hi,base,index⟩,bound⟩ := old
  exact ⟨⟨rt,ptr.mono keep,num.mono keep⟩,⟨side,hi,base.mono keep,index.mono keep⟩,bound.mono keep⟩

theorem operand_of {v n w}
    (pub : NavigationPublishSplit.Published (Locate.addr c 0) f fb c.tag h p d hd v n ord nav node.2 w)
    (view : Shield.Visible (Locate.addr c 0) f fb c.tag h p hd node.2 A)
    (numeric : Shield.Numeric h d A) (safe : p∉A ∧ d∉A ∧ hd∉A)
    (free : ∀i,marker h d=some (.ptr i) → i∉A)
    (eq : id_ node=p) :
    ∃lo,Operand c (mask h A) fb f id_ node hd lo := by
  obtain ⟨side,lo,hi,base,index,tip⟩ := operand pub view numeric safe free id_ node eq
  obtain ⟨rt,_,_,_,⟨row,rd,ptr⟩,_,data,_⟩ := view
  refine ⟨lo,?_,⟨side,hi,base,index⟩,tip⟩
  rw [mask_project,eq]
  exact ⟨rt,⟨row,(lookup_mask _ safe.1).trans rd,ptr⟩,data⟩

namespace Divided
variable (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
include made

theorem safe (inside : A⊆(a.kept (c.page z.1) u.heap).keys) :
    (c.page z.1∉A ∧ a.descriptor∉A ∧ a.header∉A) ∧ (p∉A ∧ d∉A ∧ hd∉A) := by
  have separate := inside.trans (Payload.kept made.twins.keep)
  rw [spare_keys,spare_keys] at separate
  have away {i} (hi : i∈A) := (Finset.mem_sdiff.mp (separate hi)).2
  have other {i} (hi : i∈A) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (separate hi)).1).2
  exact ⟨⟨fun h => away h (by simp),fun h => away h (by simp),fun h => away h (by simp)⟩,
    fun h => other h (by simp),fun h => other h (by simp),fun h => other h (by simp)⟩

theorem operands (inside : A⊆(a.kept (c.page z.1) u.heap).keys)
    (tip : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉A)
    (st : Stage c post epoch fb x z o a r u b source q)
    (earlier : z.1<epoch.tree.fresh) :
    ∃lo hi,Operand post (mask v.heap A) fb (flags a r epoch) (pointers post epoch p)
        (branch post (z.1,l)) a.header lo ∧
      Operand post (mask v.heap A) fb (flags a r epoch) (pointers post epoch p)
        (branch post (epoch.tree.fresh+2,k')) hd hi := by
  obtain ⟨safeL,safeR⟩ := made.safe inside
  have first : pointers post epoch p (branch post (z.1,l))=c.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega),st.g.address _ st.active]
  have second : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=p := Function.update_self ..
  have lhs : (branch post (z.1,l)).2=namedSide c l := by
    change namedSide post l=_
    simp only [namedSide,st.g.tag]
  have rhs : (branch post (epoch.tree.fresh+2,k')).2=namedSide c k' := by
    change namedSide post k'=_
    simp only [namedSide,st.g.tag]
  have twins := made.twins
  rw [←lhs,←rhs] at twins
  obtain ⟨lo,one⟩ := operand_of twins.left twins.lview twins.lkey safeL
    (fun i hit => tip i (made.mark.symm.trans hit)) first
  obtain ⟨hi,two⟩ := operand_of twins.right twins.rview twins.rkey safeR
    (fun i hit mem => (twins.fresh i hit).1 (inside mem)) second
  exact ⟨lo,hi,one,two⟩

end Divided
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
