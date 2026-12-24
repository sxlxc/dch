module

public import DCH.Hull.ChartBucketNumeric
public import DCH.Parametric.NavigationBuildMachine
import Mathlib.Tactic

/-! Prepare a resident for insertion into its first parent. The same
descriptor serves query navigation and page packing. The terminal and
numeric endpoint belong to this resident and are outside the parent's
routing arenas. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage.Tip
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic.RecordKeys.QueryPageMachine (endpoint)
open Sentinels.Symbolic.RecordKeys.PageKeyMachine (CutAt)
open Sentinels.Symbolic.RecordKeys.PageEditMachine (Ref)
open Registry.Native (Mem fresh fresh_free addKey)
open Merger.Physical.BridgeCode (Script Atom)
open scoped Classical

def key (x : Key) : Row := Function.update (Function.update (fun _ => .nil) 0
  (.scalar (endpoint x).num)) 1 (.scalar (endpoint x).den)
def terminal (r : ℕ) : Row := Function.update (fun _ => .nil) 2 (.ptr r)
def descriptor (n z : ℕ) : Row := Function.update
  (Function.update (Function.update (fun _ => .nil) 0 (.ptr n)) 1 (.ptr n)) 2 (.ptr z)

def ratio : Program := emit 11 [(0,9),(1,10)]
def leaf : Program := emit 12 [(2,0)]
def record : Program := emit 13 [(0,11),(1,11),(2,12)]
def attach : Numeric.Code := .atom (.write 0 3 13)
def program : Program := .seq 13 (Numeric.code.code 13) (.seq 13 ratio (.seq 13 leaf
  (.seq 13 record (attach.code 13))))

structure Built (h k : Rows 6) (x : Key) (v : Row) (r n z d : ℕ) : Prop where
  prec : k.lookup n=some (key x)
  terminal_ : k.lookup z=some (terminal r)
  descriptor_ : k.lookup d=some (descriptor n z)
  resident : k.lookup r=some (Function.update v 3 (.ptr d))
  same : ∀j∈h.keys,j≠r → k.lookup j=h.lookup j
  keys : k.keys=insert d (insert z (insert n h.keys))
  fresh : ∀j∈[n,z,d],j∉h.keys
  apart : [n,z,d].Nodup

theorem program_runs (s : Mem) {i fb r v} (x : Key) (ptr : s.reg 1=.ptr i)
    (arg : CutAt (Arena.project s.heap) fb i (.key x)) (page : s.reg 0=.ptr r)
    (read : s.heap.lookup r=some v) :
    ∃t n z d,program.Runs s t 56 (s.size+3) ∧ t.reg 0=.ptr r ∧ t.reg 13=.ptr d ∧
      Built s.heap t.heap x v r n z d := by
  obtain ⟨u,convert,heap,stay,_,num,den⟩ := Numeric.code_exec s x ptr arg
  let n := fresh u.heap
  let b : Mem := ⟨Function.update u.reg 11 (.ptr n),u.heap.insert n (key x)⟩
  let z := fresh b.heap
  let c : Mem := ⟨Function.update b.reg 12 (.ptr z),b.heap.insert z (terminal r)⟩
  let d := fresh c.heap
  let w : Mem := ⟨Function.update c.reg 13 (.ptr d),c.heap.insert d (descriptor n z)⟩
  let t : Mem := ⟨w.reg,w.heap.insert r (Function.update v 3 (.ptr d))⟩
  have first : ratio.Runs u b 6 (u.size+1) := by
    have eq : key x=payload (Function.update u.reg 11 (.ptr n)) [(0,9),(1,10)] (fun _ => .nil) := by
      simp [key,payload,num,den]
    unfold b;rw [eq];exact emit_runs u 11 [(0,9),(1,10)]
  have fixed := stay.trans page
  have second : leaf.Runs b c 4 (b.size+1) := by
    have eq : terminal r=payload (Function.update b.reg 12 (.ptr z)) [(2,0)] (fun _ => .nil) := by
      simp [terminal,payload,b,fixed]
    unfold c;rw [eq];exact emit_runs b 12 [(2,0)]
  have third : record.Runs c w 8 (c.size+1) := emit_runs c 13 [(0,11),(1,11),(2,12)]
  have fn : n∉u.heap.keys := fresh_free _
  have fz : z∉insert n u.heap.keys := by rw [←addKey _ _ (key x)];exact fresh_free _
  have fd : d∉insert z (insert n u.heap.keys) := by
    rw [←addKey _ _ (key x),←addKey _ _ (terminal r)];exact fresh_free _
  simp only [Finset.mem_insert,not_or] at fz fd
  have live : r∈u.heap.keys := by rw [heap];exact Finmap.mem_of_lookup_eq_some read
  have keep (j) (hj : j∈u.heap.keys) : w.heap.lookup j=u.heap.lookup j := by
    have off (i) (hi : i∉u.heap.keys) : j≠i := fun eq => hi (eq ▸ hj)
    exact (Finmap.lookup_insert_of_ne _ (off _ fd.2.2)).trans
      ((Finmap.lookup_insert_of_ne _ (off _ fz.2)).trans (Finmap.lookup_insert_of_ne _ (off _ fn)))
  have ptr' : w.reg 0=.ptr r := fixed
  have addr : w.reg 13=.ptr d := rfl
  have cell : w.heap.lookup r=some v := by rw [keep _ live,heap,read]
  have out : attach.exec w=some t := by simp [attach,Script.exec,Atom.exec,t,ptr',addr,cell]
  have all_ := Routine.seq_runs 13 (Numeric.code.sound 13 convert).1
    (Routine.seq_runs 13 first (Routine.seq_runs 13 second (Routine.seq_runs 13 third (attach.sound 13 out).1)))
  have miss (i) (hi : i∉u.heap.keys) : i≠r := fun eq => hi (eq ▸ live)
  refine ⟨t,n,z,d,all_.mono (by decide) ?_,ptr',addr,?_,?_,?_,Finmap.lookup_insert _,?_,?_,?_,?_⟩
  · have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
    have hb := first.output_size
    have hc := second.output_size
    have hw := third.output_size
    omega
  · exact (Finmap.lookup_insert_of_ne _ (miss _ fn)).trans
      ((Finmap.lookup_insert_of_ne _ (Ne.symm fd.2.1)).trans
      ((Finmap.lookup_insert_of_ne _ (Ne.symm fz.1)).trans (Finmap.lookup_insert _)))
  · exact (Finmap.lookup_insert_of_ne _ (miss _ fz.2)).trans
      ((Finmap.lookup_insert_of_ne _ (Ne.symm fd.1)).trans (Finmap.lookup_insert _))
  · exact (Finmap.lookup_insert_of_ne _ (miss _ fd.2.2)).trans (Finmap.lookup_insert _)
  · intro j hj ne
    rw [←heap] at hj ⊢
    exact (Finmap.lookup_insert_of_ne _ ne).trans (keep _ hj)
  · change (w.heap.insert r _).keys=_
    rw [addKey,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some cell)]
    simp only [w,c,b,addKey,heap]
  · rw [←heap];simp [fn,fz.2,fd.2.2]
  · simp [Ne.symm fz.1,Ne.symm fd.1,Ne.symm fd.2.1]

theorem Built.ref_after {h k q x v r n z d} (made : Built h k x v r n z d)
    (keep : ∀j∈[n,z,d],(q : Rows 6).lookup j=k.lookup j)
    {α : Type} (addr : α→ℕ) (p : α) (site : addr p=r) :
    Ref addr (Arena.project q) (.tip ⟨p,x,x⟩) d := by
  have kd : Arena.dataFields (F:=4) (key x)=Sentinels.Symbolic.RecordKeys.PageEditMachine.keyRow (endpoint x) := by
    funext j;fin_cases j <;> rfl
  have nr := (data ((keep n (by simp)).trans made.prec)).trans (congrArg some kd)
  refine ⟨n,n,z,?_,nr,nr,.tip ?_⟩
  · apply (data ((keep d (by simp)).trans made.descriptor_)).trans;apply congrArg some;funext j;fin_cases j <;> rfl
  · change (Arena.project (F:=4) q).lookup z=some (BTree.Addressed.DirectoryMachine.row .nil .nil (.ptr (addr p)) .nil)
    rw [site];apply (data ((keep z (by simp)).trans made.terminal_)).trans;apply congrArg some;funext j;fin_cases j <;> rfl

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage.Tip
