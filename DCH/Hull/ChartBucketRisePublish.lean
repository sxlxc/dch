module

public import DCH.Hull.ChartBucketRiseInstall
import Mathlib.Tactic

/-! Both split results on one heap. The proof tracks six-field caller
records, metadata, disjoint resident arenas and a newly allocated marker. -/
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


theorem live {r d a : ℕ} {v : Image} (res : NavigationRepack.Resident h r d a v n ord nav) :
    ∀i∈(r::d::a::ord)++nav,i∈h.keys := by
  obtain ⟨_,rr,_⟩ := res.tip.field
  obtain ⟨_,_,dr,_,_,_⟩ := res.tip.descriptor
  obtain ⟨_,ar,_⟩ := res.base.header
  have ok : (Arena.clearedRows h ord).keys⊆h.keys := by
    rw [NavigationProtectedRefresh.cleared_keys]
    exact Finset.sdiff_subset
  intro i hit
  simp only [List.mem_append,List.mem_cons] at hit
  rcases hit with (rfl|rfl|rfl|mem)|mem
  · exact ok (Finmap.mem_of_lookup_eq_some rr)
  · exact ok (Finmap.mem_of_lookup_eq_some dr)
  · exact ok (Finmap.mem_of_lookup_eq_some ar)
  · exact res.receipt.managed.live (List.mem_toFinset.mpr mem)
  · exact ok (res.nav.managed.live (List.mem_toFinset.mpr mem))

theorem use_spare {r d a : ℕ} (keep : Preserves h k) :
    Preserves (spare h r d a ord nav) (spare k r d a ord nav) :=
  hide (hide keep _) _

/-- The base is the old heap excluding both directory arenas and the page
handles. The two published pages own separate writable sets of rows. -/
structure Twins (addr slot_ : α→ℕ) (fb : Row) (tag : Point→ℕ) (base k : Rows 6) (A : Finset ℕ)
    (r d a q e b : ℕ) (v : Image) (n : ℕ) (ol nl or_ nr : List ℕ)
    (sl sr : Sentinels.Symbolic.RecordKeys.Store α) (wl wr : Word) : Prop where
  left : Published addr slot_ fb tag k r d a v n ol nl sl wl
  right : Published addr slot_ fb tag k q e b emptyImage 0 or_ nr sr wr
  lview : Visible addr slot_ fb tag k r a sl A
  rview : Visible addr slot_ fb tag k q b sr A
  lkey : Shield.Numeric k d A
  rkey : Shield.Numeric k e A
  outside : NavigationRepack.Resident (spare k q e b or_ nr) r d a v n ol nl
  keep : Preserves base (spare (spare k q e b or_ nr) r d a ol nl)
  fresh : ∀i,marker k e=some (.ptr i) → i∉base.keys ∧ i∉(r::d::a::ol)++nl

open NavigationPublishSplit (select)

theorem publish_runs {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
    (fallbackL fallbackR : Sentinels.Symbolic.RecordKeys.Item α) (left right : List (Sentinels.Symbolic.RecordKeys.Item α))
    (arityL arityR : ℕ) (ordinary history : List ℕ) {v n fb tag i j wl wr}
    (resident : NavigationRepack.Resident s.heap r d a v n ordinary history)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=wl)
    (dest : s.reg 45=.ptr r) (first : s.reg 17=wl) (second : s.reg 47=wr)
    (lc : s.reg 40=.scalar (arityL:ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) (.tip fallbackL) i)
    (rtip : Ref child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) (.tip fallbackR) j)
    (lm : Forest child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) wl (left.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (rm : Forest child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) wr (right.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (lb : ∀e∈left,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) e)
    (rb : ∀e∈right,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) e)
    (safe : A⊆(spare s.heap r d a ordinary history).keys) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackL left arityL).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackR right arityR).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,NavigationPublishSplit.program.Runs s t (4*(ordinary.length+history.length)+NavigationPublishSplit.work left.length Nl+NavigationPublishSplit.work right.length Nr+164)
        (s.size+17+footprint left.length Nl+footprint right.length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Twins child slot fb tag (spare s.heap r d a ordinary history) t.heap A
        r d a q e b v n ol nl or_ nr sl sr wl wr ∧
      ol.length≤1+12*left.length ∧ or_.length≤1+12*right.length ∧
      nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ordinary.length+history.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      higher t.heap r=higher s.heap r ∧ marker t.heap d=marker s.heap d := by
  let sl := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackL left arityL).ret
  let sr := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackR right arityR).ret
  let Nl := NavigationTraversal.count sl.dir
  let Nr := NavigationTraversal.count sr.dir
  let inp := s.base (R:=47) (K:=2)
  have safe' : A⊆(Arena.clearedRows s.heap ordinary).keys := by
    intro j hit
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (safe hit)
    exact Finmap.mem_of_lookup_eq_some (localKept _ (r::d::a::history) _ _ rd)
  obtain ⟨m,ol,nl,firstRun,residentPtr,leftState,lvis,olSize,nlSize,ms,fixed,high,term,lkey⟩ :=
    repack inp fallbackL left arityL resident head dest first lc ln ltip lm lb safe'
  let x := m.extend (s.extra (R:=47) (K:=2))
  have firstCall := NavigationRepack.program.bank_runs (s.extra (R:=47) (K:=2)) firstRun
  rw [PointerMachine.Store.extend_base] at firstCall
  change spare m.heap r d a ol nl=spare s.heap r d a ordinary history at fixed
  have grow : Preserves (spare s.heap r d a ordinary history) m.heap := by
    rw [←fixed]
    exact spare_kept m.heap r d a ol nl
  have keep : Kept (NavigationPublishSplit.available s.heap r d a ordinary (More A history))
      (Arena.project (mask m.heap A)) := by
    rw [←protected_project]
    exact projected (hide grow A.toList)
  have liveA : A⊆m.heap.keys := by
    intro j hit
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (safe hit)
    exact Finmap.mem_of_lookup_eq_some (grow _ _ rd)
  have full_ := NavigationSpliceRepack.localKept m.heap ol
  obtain ⟨p,pR,de⟩ := leftState.resident.tip.field
  have px : x.heap.lookup r=some p := full_ _ _ pR
  let z := (((x.put 17 wr).put 40 (.scalar (arityR:ℝ))).put 47 (.ptr r)).put 48 (.ptr d)
  have select_ : select.exec x=some z := by
    simp [select,ops,Script.exec,Atom.exec,Assignment.eval,PointerMachine.Store.put,Function.update,z,show x.reg 47=wr from second,
      show x.reg 48=.scalar (arityR:ℝ) from rc,show x.reg 45=.ptr r from residentPtr,px,de]
  let arg := z.base (R:=47) (K:=2)
  obtain ⟨u,q,e,b,or_,nr,secondRun,qptr,rightState,rvis,orSize,nrSize,us,stay,rkey,fresh⟩ :=
    install arg fallbackR right arityR (w:=wr) rfl rfl rn
      (rtip.mono keep) (rm.mono keep) (fun e hit => (rb e hit).mono keep) liveA
  let y := u.extend (z.extra (R:=47) (K:=2))
  have secondCall := NavigationInstall.program.bank_runs (z.extra (R:=47) (K:=2)) secondRun
  rw [PointerMachine.Store.extend_base] at secondCall
  have extended : Preserves m.heap u.heap :=
    fun j row hit => spare_kept _ q e b or_ nr _ _ (stay j row hit)
  obtain ⟨p',pr',de'⟩ := rightState.resident.tip.field
  have py : y.heap.lookup q=some p' := NavigationSpliceRepack.localKept _ or_ _ _ pr'
  let t := (y.put 1 (.ptr d)).put 2 (.ptr e)
  have finish_ : NavigationPublishSplit.finish.exec y=some t := by
    simp [NavigationPublishSplit.finish,ops,Script.exec,Atom.exec,Assignment.eval,PointerMachine.Store.put,Function.update,t,show y.reg 48=.ptr d from rfl,
      show y.reg 45=.ptr q from qptr,py,de']
  have all_ := Routine.seq_runs 0 firstCall (Routine.seq_runs 0 (select.sound 0 select_).1 (Routine.seq_runs 0 secondCall (NavigationPublishSplit.finish.sound 0 finish_).1))
  have middle := NavigationSpliceRepack.lift leftState.resident stay
  have distinct : q≠r := by
    have mem := live middle r (by simp)
    rw [spare_keys,Finset.mem_sdiff,List.mem_toFinset] at mem
    exact fun eq => mem.2 (by simp [eq])
  have twins : Twins child slot fb tag (spare s.heap r d a ordinary history) u.heap A
      r d a q e b v n ol nl or_ nr sl sr wl wr := by
    refine ⟨leftState.mono extended,rightState,lvis.move (projected extended),rvis,lkey.move extended,rkey,middle,?_,?_⟩
    · rw [←fixed]
      exact use_spare stay
    · intro j hit
      have new_ : j∉m.heap.keys := fresh j hit
      refine ⟨fun mem => ?_,fun mem => new_ (live leftState.resident _ mem)⟩
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
      exact new_ (Finmap.mem_of_lookup_eq_some (grow _ _ rd))
  refine ⟨t,q,e,b,ol,nl,or_,nr,all_.mono ?_ ?_,rfl,rfl,rfl,qptr,distinct,twins,
    olSize,orSize,nlSize,nrSize,?_,?_,?_⟩
  · change 4*ordinary.length+18*(600*left.length+14)+4*history.length+18*(236*Nl+117)+57+1+
        (8+1+(18*(600*right.length+14)+18*(236*Nr+117)+88+1+4))≤4*(ordinary.length+history.length)+NavigationPublishSplit.work left.length Nl+NavigationPublishSplit.work right.length Nr+164
    unfold NavigationPublishSplit.work;omega
  · change max (max s.size (s.size-ordinary.length+1+12*left.length+5+6*Nl)) (max m.size (max (m.size+10+12*right.length+6*Nr) u.size))≤_
    change u.size=m.size+4+or_.length+nr.length at us
    change m.size+ordinary.length+history.length=s.size+ol.length+nl.length at ms
    change nl.length≤4+6*Nl at nlSize
    change nr.length≤4+6*Nr at nrSize
    change _≤s.size+17+(12*left.length+6*Nl)+(12*right.length+6*Nr)
    omega
  · change u.size+ordinary.length+history.length=s.size+4+ol.length+nl.length+or_.length+nr.length
    change u.size=m.size+4+or_.length+nr.length at us
    change m.size+ordinary.length+history.length=s.size+ol.length+nl.length at ms
    omega

  · have px' : m.heap.lookup r=some p := px
    exact (congrArg (Option.map (Arena.linkFields (F:=4))) ((extended _ _ px').trans px'.symm)).trans high
  · obtain ⟨row,rd,_⟩ := leftState.head
    exact (congrArg (Option.map (fun w : Fin 6 → Word => w 2)) ((extended _ _ rd).trans rd.symm)).trans term

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
