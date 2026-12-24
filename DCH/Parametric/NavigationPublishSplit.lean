module

public import DCH.Parametric.NavigationInstall
public import DCH.Parametric.NavigationSpliceRepack
import Mathlib.Tactic

/-! Publish the two resident pages of a split. The left page keeps its
geometric index and stable handle. The right page starts with a fresh index.
The returned descriptor pointers are the operands for the next parent edit. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPublishSplit
open PointerMachine HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationCommit (core)
open NavigationSpliceRepack (Preserves)
open Incremental.ResidentBase (Image emptyImage)
open scoped Classical

abbrev Mem := PointerMachine.Store 49 6
abbrev Code := Script 49 6
def select : Code := ops [.assignment (.copy 47 17),.assignment (.copy 48 40),.assignment (.copy 45 47),.read 45 3 48]
def finish : Code := ops [.assignment (.copy 48 1),.read 45 3 2]
def program := Routine.seq 0 (NavigationRepack.program.bank 2) (.seq 0 (select.code 0)
  (.seq 0 (NavigationInstall.program.bank 2) (finish.code 0)))

def available (h : Rows 6) (r d a : ℕ) (ordinary history : List ℕ) :=
  core (Arena.clearedRows h ordinary) r d a history

theorem available_kept (h : Rows 6) (r d a : ℕ) (ordinary history : List ℕ) :
    Kept (available h r d a ordinary history) (Arena.project h) := by
  rw [available,NavigationPageArena.flat]
  intro i row rd
  exact NavigationSpliceRepack.projected (NavigationSpliceRepack.localKept h ordinary) _ _
    (NavigationSpliceRepack.localKept _ (r::d::a::history) i row rd)

structure Published {α : Type} (child slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 6)
    (r d a : ℕ) (v : Image) (n : ℕ) (ord nav : List ℕ) (st : RecordKeys.Store α) (w : Word) : Prop where
  resident : NavigationRepack.Resident h r d a v n ord nav
  head : ∃ row,h.lookup d=some row ∧ row 4=w
  directory : ∃ side lo hi root, NavigationRenewal.Source child slot id fb tag h r st a root nav ∧
    NavigationSidecar.At child slot fb tag (Arena.project h) st side lo hi ∧
    NavigationBuildMachine.Bounds id (fun _ : ℕ => lo) fb tag (Arena.project h) (PageResidentMachine.item r st.dir) ∧
    HierarchySeekMachine.Held (Arena.project h) a 3 (.ptr side)

theorem Published.mono {α : Type} {child slot : α→ℕ} {fb tag h k r d a v n ord nav st w}
    (p : Published child slot fb tag h r d a v n ord nav st w) (keep : Preserves h k) :
    Published child slot fb tag k r d a v n ord nav st w := by
  obtain ⟨side,lo,hi,root,src,ext_,bound,bind⟩ := p.directory
  obtain ⟨row,rd,edge⟩ := p.head
  have all_ := NavigationSpliceRepack.projected keep
  have local_ := NavigationReplay.pruned_mono (a::nav) keep
  exact ⟨NavigationSpliceRepack.lift p.resident keep,⟨_,keep _ _ rd,edge⟩,side,lo,hi,root,
    ⟨src.entry.mono all_,src.ordinary.mono local_,src.canonical,fun e mem => (src.bounds e mem).mono local_,src.indexed.mono local_⟩,
    ext_.mono all_,bound.mono all_,bind.mono all_⟩

def work (len N : ℕ) := 18*(600*len+14)+18*(236*N+117)
def footprint (len N : ℕ) := 12*len+6*N

theorem publish_runs {α : Type} (child slot : α→ℕ) (s : Mem) (r d a : ℕ)
    (fallbackL fallbackR : RecordKeys.Item α) (left right : List (RecordKeys.Item α))
    (arityL arityR : ℕ) (ordinary history : List ℕ) {v n fb tag i j wl wr}
    (resident : NavigationRepack.Resident s.heap r d a v n ordinary history)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=wl)
    (dest : s.reg 45=.ptr r) (first : s.reg 17=wl) (second : s.reg 47=wr)
    (lc : s.reg 40=.scalar (arityL:ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref child (available s.heap r d a ordinary history) (.tip fallbackL) i)
    (rtip : Ref child (available s.heap r d a ordinary history) (.tip fallbackR) j)
    (lm : Forest child (available s.heap r d a ordinary history) wl (left.map RecordKeys.Page.tip))
    (rm : Forest child (available s.heap r d a ordinary history) wr (right.map RecordKeys.Page.tip))
    (lb : ∀e∈left,NavigationBuildMachine.Bounds child slot fb tag (available s.heap r d a ordinary history) e)
    (rb : ∀e∈right,NavigationBuildMachine.Bounds child slot fb tag (available s.heap r d a ordinary history) e) :
    let sl := (RecordKeys.Store.pack fallbackL left arityL).ret
    let sr := (RecordKeys.Store.pack fallbackR right arityR).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,program.Runs s t (4*(ordinary.length+history.length)+work left.length Nl+work right.length Nr+164)
        (s.size+17+footprint left.length Nl+footprint right.length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Published child slot fb tag t.heap r d a v n ol nl sl wl ∧
      Published child slot fb tag t.heap q e b emptyImage 0 or_ nr sr wr ∧
      ol.length≤1+12*left.length ∧ or_.length≤1+12*right.length ∧
      nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ordinary.length+history.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      Kept (available s.heap r d a ordinary history) (available t.heap q e b or_ nr) ∧
      (∀j row,j≠r → j≠d → j≠a → j∉history → (Arena.clearedRows s.heap ordinary).lookup j=some row → t.heap.lookup j=some row) := by
  let sl := (RecordKeys.Store.pack fallbackL left arityL).ret
  let sr := (RecordKeys.Store.pack fallbackR right arityR).ret
  let Nl := NavigationTraversal.count sl.dir
  let Nr := NavigationTraversal.count sr.dir
  let inp := s.base (R:=47) (K:=2)
  obtain ⟨m,ol,nl,side,lo,hi,root,firstRun,_,_,_,residentPtr,rep,source,side_,cached,edge,olSize,nlSize,ms,fixed,frame,_,high⟩ :=
    NavigationRepack.repack_runs child slot id (fun _ : ℕ => 0) inp r fallbackL left arityL ordinary history
      resident first (fun z => (ln z).elim) dest lc ltip lm (fun e mem => lb e (by simpa [ln] using mem))
  let x := m.extend (s.extra (R:=47) (K:=2))
  have firstCall := NavigationRepack.program.bank_runs (s.extra (R:=47) (K:=2)) firstRun
  rw [Store.extend_base] at firstCall
  obtain ⟨desc,atD,stream⟩ := head
  obtain ⟨md,rd,_⟩ := rep.receipt.head
  have retained : md 4=wl := (show md 4=desc 4 by simpa only [rd,show inp.heap.lookup d=some desc from atD,Option.map_some,Option.some.injEq] using high).trans stream
  have leftState : Published child slot fb tag m.heap r d a v n ol nl sl wl :=
    ⟨rep,⟨_,rd,retained⟩,side,lo,hi,root,source,side_,cached.changeSlot (by simp [PageResidentMachine.item]),edge⟩
  have keep : Kept (available s.heap r d a ordinary history) (Arena.project m.heap) := by
    change available m.heap r d a ol nl=available s.heap r d a ordinary history at fixed
    rw [←fixed];exact available_kept m.heap r d a ol nl
  have full_ := NavigationSpliceRepack.localKept m.heap ol
  obtain ⟨p,pR,de⟩ := rep.tip.field
  have px : x.heap.lookup r=some p := full_ _ _ pR
  let z := (((x.put 17 wr).put 40 (.scalar (arityR:ℝ))).put 47 (.ptr r)).put 48 (.ptr d)
  have select_ : select.exec x=some z := by
    simp [select,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,z,show x.reg 47=wr from second,
      show x.reg 48=.scalar (arityR:ℝ) from rc,show x.reg 45=.ptr r from residentPtr,px,de]
  let arg := z.base (R:=47) (K:=2)
  obtain ⟨u,q,e,b,or_,nr,side',lo',hi',root',install,rep',qptr,fresh,src',sideR,bound',pub',head',orSize,nrSize,us,stay,_,survives⟩ :=
    NavigationInstall.install_runs child slot arg fallbackR right arityR (w:=wr) rfl rfl rn
      (rtip.mono keep) (rm.mono keep) (fun e hit => (rb e hit).mono keep)
  let y := u.extend (z.extra (R:=47) (K:=2))
  have secondCall := NavigationInstall.program.bank_runs (z.extra (R:=47) (K:=2)) install
  rw [Store.extend_base] at secondCall
  have extended : Preserves m.heap u.heap := fun j row hit => (stay j (Finmap.mem_of_lookup_eq_some hit)).trans hit
  have rightState : Published child slot fb tag u.heap q e b emptyImage 0 or_ nr sr wr :=
    ⟨rep',head',side',lo',hi',root',src',sideR,bound'.changeSlot (by simp [PageResidentMachine.item]),pub'⟩
  obtain ⟨p',pr',de'⟩ := rep'.tip.field
  have py : y.heap.lookup q=some p' := NavigationSpliceRepack.localKept _ or_ _ _ pr'
  let t := (y.put 1 (.ptr d)).put 2 (.ptr e)
  have finish_ : finish.exec y=some t := by
    simp [finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,t,show y.reg 48=.ptr d from rfl,
      show y.reg 45=.ptr q from qptr,py,de']
  have all_ := Routine.seq_runs 0 firstCall (Routine.seq_runs 0 (select.sound 0 select_).1 (Routine.seq_runs 0 secondCall (finish.sound 0 finish_).1))
  have distinct : q≠r := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some px)
  refine ⟨t,q,e,b,ol,nl,or_,nr,all_.mono ?_ ?_,rfl,rfl,rfl,qptr,distinct,leftState.mono extended,rightState,olSize,orSize,nlSize,nrSize,?_,
    fun j row hit => survives _ _ (keep j row hit),fun j row hr hd ha hn hit => extended _ _ (frame j row hr hd ha hn hit)⟩
  · change 4*ordinary.length+18*(600*left.length+14)+4*history.length+18*(236*Nl+117)+57+1+
        (8+1+(18*(600*right.length+14)+18*(236*Nr+117)+88+1+4))≤4*(ordinary.length+history.length)+work left.length Nl+work right.length Nr+164
    unfold work;omega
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

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPublishSplit
