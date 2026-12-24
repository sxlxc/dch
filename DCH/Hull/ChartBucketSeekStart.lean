module

public import DCH.Hull.ChartBucketSeekPath
import Mathlib.Tactic

/-! Enter a positive-height directory using its published sidecar
pointer. A single temporary record supplies the top continuation.
No root key pointer has to survive in a register across edits. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open HierarchySeekMachine (Handles Stored Held)
open BucketMemory.Native.Historical (Preserves)
open Registry.Native (fresh fresh_free)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

def patch (slot : Handles) (n i : ℕ) : Handles :=
  fun k t => if k<n then slot k t else i

variable {addr slot : Handles} {fb : Row} {tag : Point→ℕ} {k : ℕ}
    {h : Rows 4} {i n : ℕ} {w : Word}

theorem below {t : Sentinels.Symbolic.RecordKeys.Tree k}
    (tree : Stored addr slot fb tag h k t w) (lt : k<n) :
    Stored addr (patch slot n i) fb tag h k t w := by
  induction k generalizing w with
  | zero =>
    cases tree with
    | leaf point cut valid =>
      exact .leaf (by simpa [patch,lt] using point) (by simpa [patch,lt] using cut) valid
  | succ k ih =>
    have sub : k<n := by omega
    have eq : patch slot n i k=slot k := by ext;simp [patch,sub]
    cases tree with
    | node point header page rest =>
      exact .node (by simpa [patch,lt] using point) header (by rw [eq];exact page)
        (fun e he => ih (rest e he) sub)

theorem top {t : Sentinels.Symbolic.RecordKeys.Tree (k+1)}
    (tree : Stored addr slot fb tag h (k+1) t w) (root : Held h i 3 w) :
    Stored addr (patch slot (k+1) i) fb tag h (k+1) t w := by
  have eq : patch slot (k+1) i k=slot k := by ext;simp [patch]
  cases tree with
  | node point header page rest =>
    exact .node (by simpa [patch] using root) header (by rw [eq];exact page)
      (fun e he => below (rest e he) (Nat.lt_succ_self _))

def setup : Arena.Code width 4 := ops [.write (pin 19) 3 (pin 21),
  .assignment (.copy (pin 19) (pin 23)),.assignment (.clear phead),.assignment (.clear null_)]
def start : Prog := .seq null_ (Arena.blankPtr (pin 19)) (setup.code null_)
def row (w : Word) : Batch.Cell := Function.update (fun _ => .nil) 3 w

@[simp] theorem pin_eq (i j) : pin i=pin j ↔ i=j := by simp [pin,Arena.port,PageKeyMachine.port]
@[simp] theorem pin_head (i) : pin i≠phead := by
  intro eq
  have val := congrArg Fin.val eq
  change PageKeyMachine.Width+i.val=PageKeyMachine.Width+32+0 at val
  omega
@[simp] theorem pin_null (i) : pin i≠null_ := by
  intro eq
  have val := congrArg Fin.val eq
  change PageKeyMachine.Width+i.val=PageKeyMachine.Width+32+3 at val
  omega
@[simp] theorem head_null : phead≠null_ := by simp [phead,null_,Arena.null,Arena.head]

structure Started (s a : Mem) : Prop where
  heap : a.heap=s.heap.insert (fresh s.heap) (row (s.reg (pin 21)))
  prev : Preserves s.heap a.heap
  point : Held (Arena.project a.heap) (fresh s.heap) 3 (s.reg (pin 21))
  slot : a.reg (pin 19)=.ptr (fresh s.heap)
  save : a.reg (pin 23)=.ptr (fresh s.heap)
  page : a.reg (pin 20)=s.reg (pin 20)
  arg : a.reg (pin 22)=s.reg (pin 22)
  degree : a.reg (pin 26)=s.reg (pin 26)
  first : a.reg phead=.nil
  zero : a.reg null_=.nil

theorem start_runs (s : Mem) : ∃a,start.Runs s a 10 (s.size+1) ∧ Started s a := by
  let i := fresh s.heap
  let regs := Function.update s.reg (pin 19) (Word.ptr i)
  let v : Mem := ⟨regs,s.heap.insert i (fun _ => .nil)⟩
  have alloc : (Arena.blankPtr (pin 19)).Runs s v 1 (s.size+1) := Arena.blankPtr_runs s _
  let z : Mem := ⟨regs,s.heap.insert i (row (s.reg (pin 21)))⟩
  let a := ((z.put (pin 23) (.ptr i)).put phead .nil).put null_ .nil
  have init_ : setup.exec v=some a := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,v,z,a,regs,row]
  have combined := Routine.seq_runs null_ alloc (setup.sound null_ init_).1
  refine ⟨a,combined.mono (by decide) (max_le le_rfl alloc.output_size),rfl,?_,
    ⟨_,LeafPage.data (Finmap.lookup_insert _),rfl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j p rd
    have ne : j≠i := fun eq => (show i∉s.heap.keys from fresh_free s.heap)
      (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    exact (Finmap.lookup_insert_of_ne _ ne).trans rd
  all_goals simp [a,z,Store.put,regs,i]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
