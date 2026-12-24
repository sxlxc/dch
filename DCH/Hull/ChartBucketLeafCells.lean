module

public import DCH.Hull.ChartBucketGrowCost
import Mathlib.Tactic

/-! Assembly of a fresh leaf's four rows. The historical cut is copied
from the supplied endpoint without its navigation backlink. The new
leaf has no child. The two scalar key records below the cut are shared. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
open PointerMachine HeapFrame IntervalTree Parametric
open Registry.Native (Mem fresh fresh_free addKey)
open BucketMemory.Native.Historical (Preserves)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Row := Fin 6 → Word
abbrev Fields := List (Fin 6 × Fin 14)
abbrev Program := Routine 14 6

def fill (j : Fin 14) (fs : Fields) : Registry.Native.Code := ops (fs.map fun p => .write j p.1 p.2)

def payload (reg : Fin 14 → Word) (fs : Fields) (row : Row) : Row :=
  fs.foldl (fun r p => Function.update r p.1 (reg p.2)) row

theorem fill_exec (j : Fin 14) (fs : Fields) (reg : Fin 14 → Word) (h : Rows 6) {i}
    (ptr : reg j=.ptr i) (row : Row) :
    (fill j fs).exec ⟨reg,h.insert i row⟩=some ⟨reg,h.insert i (payload reg fs row)⟩ := by
  induction fs generalizing row with
  | nil => rfl
  | cons p fs ih =>
    simp only [fill,List.map_cons,ops,Script.exec,Atom.exec,ptr,Finmap.lookup_insert,
      Option.pure_def,Finmap.insert_insert]
    exact ih _

def emit (j : Fin 14) (fs : Fields) : Program := .seq 13 (Arena.blankPtr (R:=10) (F:=4) j)
  ((fill j fs).code 13)

theorem emit_runs (s : Mem) (j : Fin 14) (fs : Fields) :
    let i := fresh s.heap
    let reg := Function.update s.reg j (Word.ptr i)
    let row := payload reg fs (fun _ => .nil)
    (emit j fs).Runs s ⟨reg,s.heap.insert i row⟩ (2+(fill j fs).cost) (s.size+1) := by
  let i := fresh s.heap
  let reg := Function.update s.reg j (Word.ptr i)
  have alloc : (Arena.blankPtr (R:=10) (F:=4) j).Runs s
      ⟨reg,s.heap.insert i (fun _ => .nil)⟩ 1 (s.size+1) := Arena.blankPtr_runs s _
  have write := (fill j fs).sound 13 (fill_exec j fs reg s.heap (i:=i) (Function.update_self ..) (fun _ => .nil))
  exact (Routine.seq_runs 13 alloc write.1).mono le_rfl (max_le le_rfl alloc.output_size)

def cut (v : Row) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 (v 0)) 1 (v 1)) 2 (v 2)
def side (l : ℕ) : Row := Function.update (Function.update (fun _ => .nil) 2 (.ptr l)) 3 (.ptr l)
def header (e : ℕ) : Row := Function.update (Function.update (fun _ => .nil) 3 (.ptr e)) 4 (.scalar 0)
def page (a : ℕ) : Row := SecondaryHeader.initial (fun _ => .nil) a

def read : Registry.Native.Code := ops [.read 1 0 5,.read 1 1 6,.read 1 2 7,.assignment (.constant 0 8)]
def copy : Program := emit 4 [(0,5),(1,6),(2,7)]
def extent : Program := emit 3 [(2,4),(3,4)]
def owner : Program := emit 2 [(3,3),(4,8)]
def resident : Program := emit 0 [(1,2),(2,2)]
def allocate : Program := .seq 13 (read.code 13) (.seq 13 copy (.seq 13 extent (.seq 13 owner resident)))

structure Made (h k : Rows 6) (v : Row) (l e a r : ℕ) : Prop where
  clone : k.lookup l=some (cut v)
  limits : k.lookup e=some (side l)
  heap : k.lookup a=some (header e)
  node : k.lookup r=some (page a)
  earlier : Preserves h k
  fresh : ∀i∈[l,e,a,r],i∉h.keys
  apart : [l,e,a,r].Nodup
  live : k.keys=insert r (insert a (insert e (insert l h.keys)))


theorem allocate_runs (s : Mem) {i v} (ptr : s.reg 1=.ptr i) (rd : s.heap.lookup i=some v) :
    ∃t l e a r,allocate.Runs s t 38 (s.size+4) ∧ t.reg 0=.ptr r ∧ t.reg 1=.ptr i ∧ Made s.heap t.heap v l e a r := by
  let x := (((s.put 5 (v 0)).put 6 (v 1)).put 7 (v 2)).put 8 (.scalar 0)
  have see : read.exec s=some x := by simp [read,ops,Script.exec,Atom.exec,Assignment.eval,ptr,rd,x,Store.put]
  let l := fresh s.heap
  let y : Mem := ⟨Function.update x.reg 4 (.ptr l),s.heap.insert l (cut v)⟩
  let e := fresh y.heap
  let z : Mem := ⟨Function.update y.reg 3 (.ptr e),y.heap.insert e (side l)⟩
  let a := fresh z.heap
  let w : Mem := ⟨Function.update z.reg 2 (.ptr a),z.heap.insert a (header e)⟩
  let r := fresh w.heap
  let t : Mem := ⟨Function.update w.reg 0 (.ptr r),w.heap.insert r (page a)⟩
  have cp : copy.Runs x y 8 (x.size+1) := emit_runs x 4 [(0,5),(1,6),(2,7)]
  have ext_ : extent.Runs y z 6 (y.size+1) := emit_runs y 3 [(2,4),(3,4)]
  have hdr : owner.Runs z w 6 (z.size+1) := emit_runs z 2 [(3,3),(4,8)]
  have res : resident.Runs w t 6 (w.size+1) := emit_runs w 0 [(1,2),(2,2)]
  have run := Routine.seq_runs 13 (read.sound 13 see).1 (Routine.seq_runs 13 cp
    (Routine.seq_runs 13 ext_ (Routine.seq_runs 13 hdr res)))
  have fl : l∉s.heap.keys := fresh_free _
  have fe : e∉insert l s.heap.keys := by rw [←addKey _ _ (cut v)];exact fresh_free _
  have fa : a∉insert e (insert l s.heap.keys) := by
    rw [←addKey _ _ (cut v),←addKey _ _ (side l)];exact fresh_free _
  have fr : r∉insert a (insert e (insert l s.heap.keys)) := by
    rw [←addKey _ _ (cut v),←addKey _ _ (side l),←addKey _ _ (header e)];exact fresh_free _
  simp only [Finset.mem_insert,not_or] at fe fa fr
  refine ⟨t,l,e,a,r,run.mono (by decide) ?_,rfl,ptr,?_,?_,?_,Finmap.lookup_insert _,?_,?_,?_,?_⟩
  · have sx : x.size=s.size := rfl
    have sy := cp.output_size
    have sz := ext_.output_size
    have sw := hdr.output_size
    omega
  · exact (Finmap.lookup_insert_of_ne _ (Ne.symm fr.2.2.1)).trans ((Finmap.lookup_insert_of_ne _ (Ne.symm fa.2.1)).trans
      ((Finmap.lookup_insert_of_ne _ (Ne.symm fe.1)).trans (Finmap.lookup_insert _)))
  · exact (Finmap.lookup_insert_of_ne _ (Ne.symm fr.2.1)).trans ((Finmap.lookup_insert_of_ne _ (Ne.symm fa.1)).trans
      (Finmap.lookup_insert _))
  · exact (Finmap.lookup_insert_of_ne _ (Ne.symm fr.1)).trans (Finmap.lookup_insert _)
  · intro j q hit
    have live := Finmap.mem_of_lookup_eq_some hit
    have diff (x) (hx : x∉s.heap.keys) : j≠x := fun eq => hx (eq ▸ live)
    exact (Finmap.lookup_insert_of_ne _ (diff _ fr.2.2.2)).trans
      ((Finmap.lookup_insert_of_ne _ (diff _ fa.2.2)).trans
      ((Finmap.lookup_insert_of_ne _ (diff _ fe.2)).trans
      ((Finmap.lookup_insert_of_ne _ (diff _ fl)).trans hit)))
  · simp [fl,fe.2,fa.2.2,fr.2.2.2]
  · simp [(Ne.symm fe.1),(Ne.symm fa.1),(Ne.symm fa.2.1),(Ne.symm fr.1),(Ne.symm fr.2.1),(Ne.symm fr.2.2.1)]
  · simp only [t,w,z,y,addKey]

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
