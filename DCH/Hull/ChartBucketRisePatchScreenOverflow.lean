module

public import DCH.Hull.ChartBucketRisePatchScreenDegree
public import DCH.Hull.ChartBucketRisePatchCrossSpine
import Mathlib.Tactic

/-! Execute overflowing key insertion and export two separately readable children. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}

open NavigationOverflow (newCells sequence)
theorem overflow_screen {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
    (st : Sentinels.Symbolic.RecordKeys.Store α) (f : Sentinels.Symbolic.RecordKeys.Page.Focus α) (degree : ℕ) (left right : Sentinels.Symbolic.RecordKeys.Item α)
    (ld rd : ℕ) (pre : List Cell) (c : Cell) (post : List Cell) (ord nav : List ℕ) {v n fb tag i j}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) r d a v n ord nav)
    (spine : Spine s.heap (pre++c::post)) (before : ∀j∈pre,j.descriptor≠c.descriptor)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=NavigationChildren.start (pre++c::post))
    (dest : s.reg 45=.ptr r) (target : s.reg 0=.ptr c.descriptor) (one : s.reg 1=.ptr ld) (two : s.reg 2=.ptr rd)
    (count : s.reg 26=.scalar (degree:ℝ)) (rightCount : s.reg 48=.scalar ((st.arity+1-degree:ℕ):ℝ))
    (positive : 0<degree) (full : 2*degree≤st.arity) (measured : (sequence f left right).length=st.arity+1)
    (ltip : Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::post)) r d a ord (More A nav)) (.tip left) i)
    (rtip : Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::post)) r d a ord (More A nav)) (.tip right) j)
    (refs : List.Forall₂ (fun z e => Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::post)) r d a ord (More A nav)) (.tip e) z)
      (pre.map Cell.descriptor++ld::rd::post.map Cell.descriptor) (sequence f left right))
    (bounds : ∀e∈sequence f left right,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available (externalHeap s.heap (pre++c::post)) r d a ord (More A nav)) e)
    (safe : A⊆(spare (externalHeap s.heap (pre++c::post)) r d a ord nav).keys)
    (free : ∀i,marker s.heap d=some (.ptr i) → i∉A) :
    ∃ t g q e time peak sl sr,(st.repair degree f (.two left right)).ret=.two sl sr ∧
      NavigationOverflow.program.Runs s t time peak ∧ t.reg 2=.ptr e ∧ t.reg 45=.ptr q ∧
      Describes t.heap d ((newCells pre c post ld rd g).take degree) ∧
      Describes t.heap e ((newCells pre c post ld rd g).drop degree) ∧
      ScreenPair child slot t.heap fb tag (A∪(cells ((newCells pre c post ld rd g).drop degree)).toFinset)
        (A∪(cells ((newCells pre c post ld rd g).take degree)).toFinset) r d q e sl sr := by
  let inp := s.base (R:=47) (K:=2)
  let prev := pre++c::post
  let es := sequence f left right
  let sl := (Sentinels.Symbolic.RecordKeys.Store.pack left (es.take degree) degree).ret
  let sr := (Sentinels.Symbolic.RecordKeys.Store.pack right (es.drop degree) (st.arity+1-degree)).ret
  obtain ⟨p,pr,port⟩ := resident.tip.field
  have actual : s.heap.lookup r=some p := localKept _ (cells prev) _ _ (localKept _ ord _ _ pr)
  obtain ⟨m,g,edit,size,fresh,chain,_,_,deg,res,_,frame,core⟩ :=
    NavigationChildren.splice_runs inp pre c post ld rd r d spine before ⟨_,actual,port⟩ head dest target one two
  let x := m.extend (s.extra (R:=47) (K:=2))
  let now := newCells pre c post ld rd g
  have call := NavigationChildren.program.bank_runs (s.extra (R:=47) (K:=2)) edit
  rw [PointerMachine.Store.extend_base] at call
  change externalHeap x.heap now=externalHeap s.heap prev at core
  have src : NavigationRepack.Resident (externalHeap x.heap now) r d a v n ord nav := core ▸ resident
  obtain ⟨row,read,hd⟩ := head
  have sep := NavigationPartition.separated resident c.address (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have entry : x.heap.lookup d=some row := (frame d (fun eq => sep.1 (by simp [eq])) (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some read))).trans read
  have same : NavigationChildren.start prev=NavigationChildren.start now := by cases pre <;> rfl
  have typed : List.Forall₂ (fun z e => Ref child (NavigationPublishSplit.available (externalHeap x.heap now) r d a ord (More A nav)) (.tip e) z.descriptor) now es := by
    rw [core];apply (List.forall₂_map_left_iff (R:=fun j e => Ref child (NavigationPublishSplit.available (externalHeap s.heap prev) r d a ord (More A nav)) (.tip e) j)
      (f:=Cell.descriptor)).mp
    simpa [now,newCells] using refs
  have fresh_ (i) (hit : marker x.heap d=some (.ptr i)) : i∉A := by
    have same_ : marker x.heap d=marker s.heap d :=
      congrArg (Option.map (fun w : Fin 6→Word => w 2)) (entry.trans read.symm)
    exact free i (same_.symm.trans hit)
  obtain ⟨t,q,e,_,_,part,_,e_,_,q_,ready⟩ := degree_screen child slot x r d a now es left right degree (st.arity+1-degree) ord nav src chain
      ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive (by change degree<(sequence f left right).length;omega)
      (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds) (core ▸ safe) fresh_
  obtain ⟨t',q',e',_,_,_,_,_,test,_,arg2,_,arg45,_,both,ls',rs',_⟩ := at_degree_runs child slot x r d a now es left right degree (st.arity+1-degree) ord nav src chain
      ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive (by change degree<(sequence f left right).length;omega)
      (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds) (core ▸ safe)
  obtain rfl := PairPage.identical part test
  obtain rfl := Word.ptr.inj (e_.symm.trans arg2)
  obtain rfl := Word.ptr.inj (q_.symm.trans arg45)
  have both_ := Routine.seq_runs 0 call part
  exact ⟨t,g,q,e,_,_,sl,sr,NavigationRepairFocus.overflow degree st f left right full,both_,e_,q_,
    ⟨both.left.head,ls'⟩,⟨both.right.head,rs'⟩,ready⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
