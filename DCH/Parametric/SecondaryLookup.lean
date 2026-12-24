module

public import DCH.Parametric.SecondaryHeader
import Mathlib.Tactic

/-! A three-port secondary lookup fits the hierarchy's four-field query
controller. Widening the identical code reads a six-field resident without
touching its ownership metadata. Time follows the actual search path. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine Merger.Physical.BridgeCode Incremental
open Incremental.ResidentBase (Image)
open Incremental.NeighborPayload
open Primal.Physical.VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

def tree (v : Image) := Columns.TreeMachine.contents v.chart.read v.chart.tree

structure ReadAt (h : HeapFrame.Rows 4) (r a : ℕ) (v : Image) : Prop where
  links : ∃ page row,h.lookup r=some page ∧ page 1=.ptr a ∧ h.lookup a=some row ∧ row 0=v.root
  index : MutableQueries.Rep v.chart.read v.chart.tree h v.points

theorem At.readable {h r a v n} (old : At h r a v n) : ReadAt (Arena.project h) r a v := by
  obtain ⟨page,rd,link,_⟩ := old.ports
  obtain ⟨row,lk,root,_⟩ := old.header
  exact ⟨⟨Arena.dataFields page,Arena.dataFields row,by simp [rd],link,by simp [lk],root⟩,old.state.index.chain.queries old.state.geometry⟩

theorem ReadAt.mono {h k r a v} (old : ReadAt h r a v) (same : ∀i∈h.keys,k.lookup i=h.lookup i) : ReadAt k r a v := by
  obtain ⟨page,row,rd,slot,lk,root⟩ := old.links
  have keep {i words} (hit : h.lookup i=some words) : k.lookup i=some words := (same i (Finmap.mem_of_lookup_eq_some hit)).trans hit
  have option {word : Word} {o : Option Point} (known : AtOption h word o) : AtOption k word o := by
    cases o with
    | none => exact known
    | some p =>
      obtain ⟨i,row,ptr,rd,coords⟩ := known
      exact ⟨i,row,ptr,keep rd,coords⟩
  refine ⟨⟨_,_,keep rd,slot,keep lk,root⟩,⟨old.index.stored.mono (fun i hi => same _ (old.index.stored.live hi)),old.index.geometry,?_⟩⟩
  apply RBTree.RBNode.All_def.mpr
  intro z hz
  obtain ⟨i,l,up,word,hit,lo,hi⟩ := RBTree.RBNode.All_def.mp old.index.payloads z hz
  exact ⟨i,l,up,word,keep hit,option lo,option hi⟩

def fetch : Columns.TreeMachine.Code := ops [.read 0 1 3,.read 3 0 0]
def fetched (s : Store 16 4) (a : ℕ) (v : Image) := (s.put 3 (.ptr a)).put 0 v.root

def lookup4 (cmd : Columns.TreeMachine.Code) : Routine 16 4 := .seq 15 (fetch.code 15) (MutableQueries.lookup cmd)

theorem fetch_exec {s : Store 16 4} {r a v} (old : ReadAt s.heap r a v) (ptr : s.reg 0=.ptr r) :
    fetch.exec s=some (fetched s a v) := by
  obtain ⟨page,row,rd,slot,lk,root⟩ := old.links
  simp [fetch,ops,Script.exec,Atom.exec,Store.put,ptr,rd,slot,lk,root,fetched]

theorem vertical4 {s : Store 16 4} {r a v} (old : ReadAt s.heap r a v) (ptr : s.reg 0=.ptr r)
    (q : Ratio) (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    let z := seek (tree v) q.value
    ∃ t,(lookup4 timeTest).Runs s t (MutableQueries.rate timeTest*z.time+5) s.size ∧ t.heap=s.heap ∧
      SmallReply (K:=13) t (z.ret.map Prod.fst) := by
  let m := fetched s a v
  obtain ⟨u,run,mem,reply⟩ := MutableQueries.vertical_path m old.index (by simp [m,fetched,Store.put,Image.root]) q num den
  have all_ := Routine.seq_runs 15 (fetch.sound 15 (fetch_exec old ptr)).1 run
  exact ⟨u,all_.mono (by change 4+1+_≤_;unfold tree;omega) (max_self _).le,mem,reply⟩

theorem contact4 {s : Store 16 4} {r a v} (old : ReadAt s.heap r a v) (ptr : s.reg 0=.ptr r)
    (q : Point) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    let z := contact (tree v) q
    ∃ t,(lookup4 (endpointTest true)).Runs s t (MutableQueries.rate (endpointTest true)*z.time+5) s.size ∧
      t.heap=s.heap ∧ SmallReply (K:=13) t z.ret := by
  let m := fetched s a v
  obtain ⟨u,run,mem,reply⟩ := MutableQueries.contact_path m old.index (by simp [m,fetched,Store.put,Image.root]) q x y
  have all_ := Routine.seq_runs 15 (fetch.sound 15 (fetch_exec old ptr)).1 run
  exact ⟨u,all_.mono (by change 4+1+_≤_;unfold tree;omega) (max_self _).le,mem,reply⟩

def lookup (cmd : Columns.TreeMachine.Code) : Routine 39 6 := (RecordFields.routine (lookup4 cmd) 2).bank 23
def local_ (s : Mem) : Store 16 4 := ⟨fun r => s.reg (Fin.castAdd 23 r),Arena.project s.heap⟩

theorem lookup_runs (s : Mem) (cmd : Columns.TreeMachine.Code) {t k ans} (run : (lookup4 cmd).Runs (local_ s) t k (local_ s).size)
    (unchanged : t.heap=(local_ s).heap) (reply : SmallReply (K:=13) t ans) :
    ∃ u,(lookup cmd).Runs s u k s.size ∧ u.heap=s.heap ∧ SmallReply (K:=36) u ans := by
  let e := Arena.metadata s.heap
  have safe : RecordFields.Stable (lookup4 cmd) := (RecordFields.script_stable _ _).seq (ResidentBase.lookup_stable cmd) _
  have raw := safe.runs e run
  have lift := (RecordFields.routine (lookup4 cmd) 2).bank_runs (s.extra (K:=23)) raw
  have ori : RecordFields.store e (local_ s)=s.base (K:=23) := congrArg (Store.mk _) (Arena.heap_project _)
  rw [ori,Store.extend_base] at lift
  let u := (RecordFields.store e t).extend (s.extra (K:=23))
  have low (i : Fin 16) : u.reg (Fin.castAdd 23 i)=t.reg i := by simp [u,Store.extend,RecordFields.store]
  refine ⟨u,lift.mono le_rfl (by simp [Store.size,local_]),?_,?_⟩
  · change RecordFields.heap e t.heap=s.heap;rw [unchanged];exact Arena.heap_project _
  · cases ans with
    | none => exact (low 0).trans reply
    | some q => exact ⟨(low 0).trans reply.1,(low 1).trans reply.2.1,(low 2).trans reply.2.2⟩

theorem vertical_runs {s : Mem} {r a v n} (at_ : At s.heap r a v n) (ptr : s.reg 0=.ptr r)
    (q : Ratio) (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    let z := seek (tree v) q.value
    ∃ t,(lookup timeTest).Runs s t (MutableQueries.rate timeTest*z.time+5) s.size ∧ t.heap=s.heap ∧
      SmallReply (K:=36) t (z.ret.map Prod.fst) := by
  obtain ⟨u,run,mem,reply⟩ := vertical4 (s:=local_ s) at_.readable ptr q num den
  exact lookup_runs _ _ run mem reply

theorem contact_runs {s : Mem} {r a v n} (at_ : At s.heap r a v n) (ptr : s.reg 0=.ptr r)
    (q : Point) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    let z := contact (tree v) q
    ∃ t,(lookup (endpointTest true)).Runs s t (MutableQueries.rate (endpointTest true)*z.time+5) s.size ∧
      t.heap=s.heap ∧ SmallReply (K:=36) t z.ret := by
  obtain ⟨u,run,mem,reply⟩ := contact4 (s:=local_ s) at_.readable ptr q x y
  exact lookup_runs _ _ run mem reply

end DCH.Parametric.SecondaryHeader
