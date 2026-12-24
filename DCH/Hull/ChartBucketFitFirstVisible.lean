module

public import DCH.Hull.ChartBucketFitFirstInstall
import Mathlib.Tactic

/-! The two actual child cells provide the input stream for the
protected directory build. The resulting owner and tip addresses
are identified by reading the same physical resident. -/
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
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}


theorem pair {addr' : α→ℕ} {time peak} {r d a : ℕ}
    (run : PairPage.program.Runs s t time peak) (ptr : t.reg 45=.ptr r)
    (made : PairPage.Built addr' slot_ fb tag xx yy s.heap t.heap r d a cs ord nav)
    (left : Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) xx)
    (right : Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) yy)
    (lo : s.reg 0=.ptr (addr xx.data)) (hi : s.reg 1=.ptr (addr yy.data)) (live : A⊆s.heap.keys) :
    Visible addr slot_ fb tag t.heap r a (PairPage.pair xx yy) A ∧
      ∀i,marker t.heap d=some (.ptr i) → i∉A := by
  have lift := NavigationSpliceRepack.projected (mask_keep s.heap A)
  obtain ⟨v,cells_,prep,head,count,mem⟩ :=
    PairPage.prepare_runs s (left.mono lift) (right.mono lift) lo hi
  have keep := NavigationSpliceRepack.projected (NavigationSpliceRepack.hide mem.earlier A.toList)
  obtain ⟨p,q,shape,first,second⟩ := mem.order
  obtain ⟨row,i,rd,arg,prev⟩ := PairPage.desc left
  obtain ⟨other,j,read,key,nxt⟩ := PairPage.desc right
  have p_ : p.descriptor=i := Up.descriptor first ⟨_,lift _ _ (LeafPage.data rd),arg⟩
  have q_ : q.descriptor=j := Up.descriptor second ⟨_,lift _ _ (LeafPage.data read),key⟩
  subst i;subst j
  have spine : Spine (mask v.heap A) cells_ := by
    refine ⟨mem.spine.unique,mem.spine.chain.move ?_⟩
    intro x hx
    exact lookup_mask _ (fun h => mem.off _ (live h) (List.mem_map_of_mem hx))
  have stream : Forest addr (Arena.project (mask v.heap A)) (NavigationChildren.start cells_)
      [.tip xx,.tip yy] := by
    apply NavigationChildren.forest addr cells_ [xx,yy] spine.chain
    rw [shape]
    exact .cons (prev.mono keep) (.cons (nxt.mono keep) .nil)
  have arity : v.reg 40=.scalar ((2:ℕ):ℝ) := by simpa using count
  obtain ⟨u,_,_,r',d',a',install_,root,desc,base,vis,free⟩ := install v head arity
    (prev.mono keep) stream (left.mono keep) (right.mono keep) (live.trans (Payload.kept mem.earlier))
  obtain rfl := PairPage.identical run (Routine.seq_runs 0 prep install_)
  obtain rfl := Word.ptr.inj (ptr.symm.trans root)
  obtain ⟨row,rd,edge⟩ := made.created.resident.tip.field
  obtain ⟨header,hit,link,_⟩ := made.created.resident.base.ports
  obtain rfl := Up.descriptor desc ⟨_,LeafPage.data (localKept _ _ _ _ rd),edge⟩
  obtain ⟨v,lookup,tag⟩ := base
  obtain rfl := Option.some.inj (lookup.symm.trans (LeafPage.data (localKept _ _ _ _ hit)))
  obtain rfl := Word.ptr.inj (tag.symm.trans link)
  exact ⟨vis,free⟩

theorem Visible.move {r a} {st : Sentinels.Symbolic.RecordKeys.Store α}
    (vis : Visible addr slot_ fb tag h r a st A)
    (keep : Kept (Arena.project h) (Arena.project k)) : Visible addr slot_ fb tag k r a st A := by
  obtain ⟨root,side,lo,hi,ptr,link,raw,nav⟩ := vis
  have free := NavigationSpliceRepack.hide keep A.toList
  exact ⟨root,side,lo,hi,ptr.mono keep,link.mono keep,raw.mono free,nav.mono free⟩

end Shield

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
