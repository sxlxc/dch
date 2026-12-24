module

public import DCH.Hull.ChartBucketRiseMounted
public import DCH.Hull.ChartBucketCarryTerms
import Mathlib.Tactic

/-! A writable internal page at arbitrary positive child height. Child
references use the page map valid before retirement and are available
outside the parent’s arenas and all secondary images. -/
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

def Edge (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) (p : ℕ) (a : Layout) (u : Cell) (e : Element) :=
  Held (Arena.project h) e.data 3 (.ptr u.descriptor) ∧
    Tip fb c.tag (Arena.project (masked a p h (images c m))) u.descriptor e ∧
    ∃i,c.active i ∧ e.data=c.page i

structure Data (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row)
    (base height : ℕ) (parent : Tier (height+2)) (T : Layout) : Prop where
  active : c.active parent.1
  stored : Reserved c m h (c.page parent.1) T
  ordinary : T.ordinary.length≤1+12*parent.2.arity
  history : T.history.length≤4+6*(3*parent.2.arity+1)
  length : T.children.length=parent.2.arity
  distinct : (T.children.map Cell.descriptor).Nodup
  source_ : Preserves source (T.kept (c.page parent.1) h)
  young : Well (height+1) (fun z => z.1<base ∧ c.active z.1) parent.2.dir
  canonical : ∀page,NavigationTraversal.Canonical (namedStore c page (height+1) parent).dir
  children : ∀page,Agree c base page →
    List.Forall₂ (Edge c m h fb (c.page parent.1) T) T.children
      (PageCollectMachine.items (namedStore c page (height+1) parent).dir)

variable {base : ℕ} (data : Data c m h source fb base height parent T)
include data

theorem locate (x : Leaf) (same : Agree c base page) :
    let f := namedFocus c page x (height+1) parent
    let rel := Edge c m h fb (c.page parent.1) T
    ∃left at_ right,T.children=left++at_::right ∧
      List.Forall₂ rel left (prior f.path) ∧ rel at_ f.entry ∧ List.Forall₂ rel right (following f.path) := by
  have named := Page.seek_named c.tag (Carry.location page (height+1)) x parent.2.dir []
  simp only [List.map_nil] at named
  let f := namedFocus c page x (height+1) parent
  have focus_ : ((namedStore c page (height+1) parent).dir.seek (Key.named c.tag x) []).ret.1=f :=
    congrArg (fun u => u.ret.1) named
  have eq := (NavigationRepairFocus.edit_order (Key.named c.tag x) (namedStore c page (height+1) parent)
    (data.canonical _) f.entry f.entry).1
  rw [focus_] at eq
  have row := data.children page same
  rw [eq] at row
  exact splitAt row

omit data in
theorem available {items : List Element} (rows : List.Forall₂ (Edge c m h fb p T) cs items) :
    List.Forall₂ (Tip fb c.tag (Carry.held T p h)) (cs.map Cell.descriptor) items := by
  rw [←Carry.held_eq]
  have keep := NavigationSpliceRepack.projected (mask_keep (T.kept p h) (images c m))
  induction rows with
  | nil => exact .nil
  | cons x _ ih => exact .cons (x.2.1.mono keep) ih

theorem shelf (x : Leaf) (same : Agree c base page)
    (selected : Held (Arena.project h) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d)) :
    ∃left at_ right,Shelf c fb h (c.page parent.1) d parent.2.arity
      (namedFocus c page x (height+1) parent) T left at_ right := by
  obtain ⟨left,at_,right,split,before,entry_,after⟩ := locate data x same
  have first := entry_.1
  have young := (retrace (Sentinels.Symbolic.powers c.tag) x data.young []).1.1
  change Held _ (page (Carry.child c x (height+1) parent).1) _ _ at first
  rw [same (Carry.child c x (height+1) parent).1 young] at first
  have eq : d=at_.descriptor := Word.ptr.inj (Carry.field_unique selected first)
  have st := data.stored.physical
  refine ⟨left,at_,right,⟨_,_,st.contents⟩,st.spine,st.head,split,eq,?_,data.length,⟨data.ordinary,data.history⟩,
    st.live,available before,available after⟩
  have nd := data.distinct
  rw [split,List.map_append,List.map_cons,List.nodup_append] at nd
  intro cell mem
  rw [eq]
  exact nd.2.2 _ (List.mem_map_of_mem mem) _ List.mem_cons_self

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
