module

public import DCH.Parametric.NavigationPartition
public import DCH.Parametric.NavigationRepairFocus
import Mathlib.Tactic

/-! Full-parent repair. The changed child may occupy any position in the
durable list. The degree counter cuts the edited stream, and the two physical
pages refine the two branches returned by `RecordKeys.Store.repair`. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationOverflow
open PointerMachine HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open NavigationChildren (Cell Spine cells start)
open NavigationSpliceRepack (externalHeap localKept)
open NavigationPublishSplit (Mem available Published work footprint)
open NavigationRepairFocus (prior following)
open Incremental.ResidentBase (Image emptyImage)
open scoped Classical

def program := Routine.seq 0 (NavigationChildren.program.bank 2) NavigationPartition.program

def sequence {α : Type} (site : RecordKeys.Page.Focus α) (left right : RecordKeys.Item α) :=
  prior site.path++left::right::following site.path

def newCells (pre : List Cell) (c : Cell) (post : List Cell) (ld rd g : ℕ) :=
  pre++⟨c.address,ld⟩::⟨g,rd⟩::post

structure Split {α : Type} (child slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 6)
    (r d a q e b : ℕ) (v : Image) (n : ℕ) (ol nl or_ nr : List ℕ)
    (sl sr : RecordKeys.Store α) (cs : List Cell) (degree : ℕ) : Prop where
  distinct : q≠r
  left : Published child slot fb tag h r d a v n ol nl sl (start (cs.take degree))
  right : Published child slot fb tag h q e b emptyImage 0 or_ nr sr (start (cs.drop degree))
  leftChildren : Spine h (cs.take degree)
  rightChildren : Spine h (cs.drop degree)

theorem overflow_runs {α : Type} (child slot : α→ℕ) (s : Mem) (r d a : ℕ)
    (st : RecordKeys.Store α) (f : RecordKeys.Page.Focus α) (degree : ℕ) (left right : RecordKeys.Item α)
    (ld rd : ℕ) (pre : List Cell) (c : Cell) (post : List Cell) (ord nav : List ℕ) {v n fb tag}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) r d a v n ord nav)
    (spine : Spine s.heap (pre++c::post)) (before : ∀j∈pre,j.descriptor≠c.descriptor)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::post))
    (dest : s.reg 45=.ptr r) (target : s.reg 0=.ptr c.descriptor) (one : s.reg 1=.ptr ld) (two : s.reg 2=.ptr rd)
    (count : s.reg 26=.scalar (degree:ℝ)) (rightCount : s.reg 48=.scalar ((st.arity+1-degree:ℕ):ℝ))
    (positive : 0<degree) (full : 2*degree≤st.arity) (measured : (sequence f left right).length=st.arity+1)
    (ltip : Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip left) ld)
    (rtip : Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip right) rd)
    (refs : List.Forall₂ (fun z e => Ref child (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (.tip e) z)
      (pre.map Cell.descriptor++ld::rd::post.map Cell.descriptor) (sequence f left right))
    (bounds : ∀e∈sequence f left right,NavigationBuildMachine.Bounds child slot fb tag (available (externalHeap s.heap (pre++c::post)) r d a ord nav) e) :
    let es := sequence f left right
    ∃ t g q e b ol nl or_ nr sl sr,(st.repair degree f (.two left right)).ret=.two sl sr ∧
      program.Runs s t (9*pre.length+6*degree+4*(ord.length+nav.length)+work (es.take degree).length (NavigationTraversal.count sl.dir)+
          work (es.drop degree).length (NavigationTraversal.count sr.dir)+229)
        (s.size+18+footprint (es.take degree).length (NavigationTraversal.count sl.dir)+footprint (es.drop degree).length (NavigationTraversal.count sr.dir)) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ g∉s.heap.keys ∧
      Split child slot fb tag t.heap r d a q e b v n ol nl or_ nr sl sr (newCells pre c post ld rd g) degree ∧
      ol.length≤1+12*(es.take degree).length ∧ or_.length≤1+12*(es.drop degree).length ∧
      nl.length≤4+6*NavigationTraversal.count sl.dir ∧ nr.length≤4+6*NavigationTraversal.count sr.dir ∧
      t.size+ord.length+nav.length=s.size+5+ol.length+nl.length+or_.length+nr.length ∧
      Kept (available (externalHeap s.heap (pre++c::post)) r d a ord nav) (available t.heap q e b or_ nr) := by
  let inp := s.base (R:=47) (K:=2)
  let prev := pre++c::post
  let es := sequence f left right
  let sl := (RecordKeys.Store.pack left (es.take degree) degree).ret
  let sr := (RecordKeys.Store.pack right (es.drop degree) (st.arity+1-degree)).ret
  obtain ⟨p,pr,port⟩ := resident.tip.field
  have actual : s.heap.lookup r=some p := localKept _ (cells prev) _ _ (localKept _ ord _ _ pr)
  obtain ⟨m,g,edit,size,fresh,chain,_,_,deg,res,_,frame,core⟩ :=
    NavigationChildren.splice_runs inp pre c post ld rd r d spine before ⟨_,actual,port⟩ head dest target one two
  let x := m.extend (s.extra (R:=47) (K:=2))
  let now := newCells pre c post ld rd g
  have call := NavigationChildren.program.bank_runs (s.extra (R:=47) (K:=2)) edit
  rw [Store.extend_base] at call
  change externalHeap x.heap now=externalHeap s.heap prev at core
  have src : NavigationRepack.Resident (externalHeap x.heap now) r d a v n ord nav := core ▸ resident
  obtain ⟨row,read,hd⟩ := head
  have sep := NavigationPartition.separated resident c.address (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have entry : x.heap.lookup d=some row := (frame d (fun eq => sep.1 (by simp [eq])) (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some read))).trans read
  have same : start prev=start now := by cases pre <;> rfl
  have typed : List.Forall₂ (fun z e => Ref child (available (externalHeap x.heap now) r d a ord nav) (.tip e) z.descriptor) now es := by
    rw [core];apply (List.forall₂_map_left_iff (R:=fun j e => Ref child (available (externalHeap s.heap prev) r d a ord nav) (.tip e) j)
      (f:=Cell.descriptor)).mp
    simpa [now,newCells] using refs
  obtain ⟨t,q,e,b,ol,nl,or_,nr,part,d_,e_,r_,q_,distinct,ls,rs,ls',rs',os,os',ns,ns',sz,keep⟩ :=
    NavigationPartition.at_degree_runs child slot x r d a now es left right degree (st.arity+1-degree) ord nav src chain
      ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive (by change degree<(sequence f left right).length;omega)
      (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds)
  have all_ := Routine.seq_runs 0 call part
  have xs : x.size=s.size+1 := size
  refine ⟨t,g,q,e,b,ol,nl,or_,nr,sl,sr,NavigationRepairFocus.overflow degree st f left right full,all_.mono ?_ ?_,d_,e_,r_,q_,fresh,
    ⟨distinct,ls,rs,ls',rs'⟩,os,os',ns,ns',?_,core ▸ keep⟩
  · let L := work (es.take degree).length (NavigationTraversal.count sl.dir)
    let R := work (es.drop degree).length (NavigationTraversal.count sr.dir)
    change 9*pre.length+32+1+(6*degree+4*(ord.length+nav.length)+L+R+196)≤9*pre.length+6*degree+4*(ord.length+nav.length)+L+R+229
    omega
  · let L := footprint (es.take degree).length (NavigationTraversal.count sl.dir)
    let R := footprint (es.drop degree).length (NavigationTraversal.count sr.dir)
    change max (s.size+1) (x.size+17+L+R)≤s.size+18+L+R
    rw [xs];omega
  · rw [xs] at sz;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationOverflow
