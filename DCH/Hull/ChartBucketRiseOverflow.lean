module

public import DCH.Hull.ChartBucketRiseDegree
public import DCH.Parametric.NavigationOverflow
import Mathlib.Tactic

/-! Insert a child at any prior position, split the updated list in place,
and publish both sides of the logical repair. -/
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
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}

open NavigationPublishSplit (Published work footprint)
open NavigationSpliceRepack (projected hide)
open Incremental.ResidentBase (Image emptyImage)
open Shield (More marker Visible)
open NavigationCommit (higher)
open BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationChildren (start RowsAt)
open NavigationPublishSplit (Mem Code)

open NavigationOverflow (newCells sequence)
theorem overflow_runs {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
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
    (safe : A⊆(spare (externalHeap s.heap (pre++c::post)) r d a ord nav).keys) :
    let es := sequence f left right
    ∃ t g q e b ol nl or_ nr sl sr,(st.repair degree f (.two left right)).ret=.two sl sr ∧
      NavigationOverflow.program.Runs s t (9*pre.length+6*degree+4*(ord.length+nav.length)+NavigationPublishSplit.work (es.take degree).length (NavigationTraversal.count sl.dir)+
          NavigationPublishSplit.work (es.drop degree).length (NavigationTraversal.count sr.dir)+229)
        (s.size+18+footprint (es.take degree).length (NavigationTraversal.count sl.dir)+footprint (es.drop degree).length (NavigationTraversal.count sr.dir)) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ g∉s.heap.keys ∧
      NavigationOverflow.Split child slot fb tag t.heap r d a q e b v n ol nl or_ nr sl sr (newCells pre c post ld rd g) degree ∧
      Twins child slot fb tag (spare (externalHeap s.heap (pre++c::post)) r d a ord nav) t.heap A
        r d a q e b v n ol nl or_ nr sl sr
          (NavigationChildren.start ((newCells pre c post ld rd g).take degree)) (NavigationChildren.start ((newCells pre c post ld rd g).drop degree)) ∧
      (∀j∈cells (newCells pre c post ld rd g),j∈(spare (spare t.heap q e b or_ nr) r d a ol nl).keys) ∧
      ol.length≤1+12*(es.take degree).length ∧ or_.length≤1+12*(es.drop degree).length ∧
      nl.length≤4+6*NavigationTraversal.count sl.dir ∧ nr.length≤4+6*NavigationTraversal.count sr.dir ∧
      t.size+ord.length+nav.length=s.size+5+ol.length+nl.length+or_.length+nr.length ∧
      higher t.heap r=higher s.heap r ∧ marker t.heap d=marker s.heap d := by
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
  obtain ⟨t,q,e,b,ol,nl,or_,nr,part,d_,e_,r_,q_,distinct,both,ls',rs',access,os,os',ns,ns',sz,high,term⟩ :=
    at_degree_runs child slot x r d a now es left right degree (st.arity+1-degree) ord nav src chain
      ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive (by change degree<(sequence f left right).length;omega)
      (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds) (core ▸ safe)
  have all_ := Routine.seq_runs 0 call part
  have xs : x.size=s.size+1 := size
  refine ⟨t,g,q,e,b,ol,nl,or_,nr,sl,sr,NavigationRepairFocus.overflow degree st f left right full,all_.mono ?_ ?_,d_,e_,r_,q_,fresh,
    ⟨distinct,both.left,both.right,ls',rs'⟩,core ▸ both,access,os,os',ns,ns',?_,?_,?_⟩
  · let L := NavigationPublishSplit.work (es.take degree).length (NavigationTraversal.count sl.dir)
    let R := NavigationPublishSplit.work (es.drop degree).length (NavigationTraversal.count sr.dir)
    change 9*pre.length+32+1+(6*degree+4*(ord.length+nav.length)+L+R+196)≤9*pre.length+6*degree+4*(ord.length+nav.length)+L+R+229
    omega
  · let L := footprint (es.take degree).length (NavigationTraversal.count sl.dir)
    let R := footprint (es.drop degree).length (NavigationTraversal.count sr.dir)
    change max (s.size+1) (x.size+17+L+R)≤s.size+18+L+R
    rw [xs];omega
  · rw [xs] at sz;omega

  · have fixed := frame r (fun eq => sep.1 (by simp [eq]))
      (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some actual))
    exact high.trans (congrArg (Option.map (Arena.linkFields (F:=4))) fixed)
  · exact term.trans (congrArg (Option.map (fun w : Fin 6 → Word => w 2)) (entry.trans read.symm))

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
