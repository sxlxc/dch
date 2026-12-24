module

public import DCH.Parametric.RegistryPacket
import Mathlib.Tactic

/-! Build a link row at an arbitrary fresh physical address. An initially
empty sentinel points to itself in both directions. A line starts detached. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode Incidence
open scoped Classical

def fresh (h : Rows 6) := h.keys.sup Nat.succ
theorem fresh_free (h : Rows 6) : fresh h∉h.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
theorem addKey (h : Rows 6) (a : ℕ) (row : Fin 6→Word) : (h.insert a row).keys=insert a h.keys := by
  ext i;simp [Finmap.mem_keys]

def blankLink (a descriptor : ℕ) (value : Word) : Fin 6→Word := ![.ptr a,.ptr a,value,.ptr descriptor,.nil,.nil]
def linkFill (k : Lane) : Code := ops [.write 4 0 4,.write 4 1 4,.write 4 2 5,.write 4 3 3,.write 3 k.slot 4]
def newLink (k : Lane) : Routine 14 6 := .seq 13 (Arena.blankPtr (R:=10) (F:=4) 4) ((linkFill k).code 13)

theorem newLink_runs (s : Mem) (k : Lane) {d row} (live : s.heap.lookup d=some row) (ptr : s.reg 3=.ptr d) :
    let a := fresh s.heap
    let newRow := Function.update row k.slot (.ptr a)
    let h := (s.heap.insert a (blankLink a d (s.reg 5))).insert d newRow
    (newLink k).Runs s ⟨Function.update s.reg 4 (.ptr a),h⟩ 12 (s.size+1) := by
  let a := fresh s.heap
  let b : Mem := ⟨Function.update s.reg 4 (.ptr a),s.heap.insert a (fun _ => .nil)⟩
  have ne : d≠a := fun eq => fresh_free _ (eq ▸ Finmap.mem_of_lookup_eq_some live)
  have run : (Arena.blankPtr (R:=10) (F:=4) 4).Runs s b 1 (s.size+1) := Arena.blankPtr_runs s 4
  have ev : (linkFill k).exec b=some ⟨b.reg,(s.heap.insert a (blankLink a d (s.reg 5))).insert d (Function.update row k.slot (.ptr a))⟩ := by
    simp [linkFill,ops,Script.exec,Atom.exec,b,ptr,Finmap.lookup_insert_of_ne _ ne,live]
    congr 3
    funext j;fin_cases j <;> rfl
  exact (Routine.seq_runs 13 run ((linkFill k).sound 13 ev).1).mono (by change 1+1+10≤12;decide) (max_le le_rfl run.output_size)

def tagValue : Ref→Word | .head _ => .scalar 0 | .line _ => .nil
def descRow (origin : ℕ) (x y : Word) : Fin 6→Word := ![.nil,.nil,.nil,.ptr origin,x,y]
def initDesc (head : Bool) : Code := ops [.write 3 3 0,.write 3 4 1,.write 3 5 2,
  .assignment (if head then .constant 0 5 else .clear 5)]
def descriptor (head : Bool) : Routine 14 6 := .seq 13 (Arena.blankPtr (R:=10) (F:=4) 3) ((initDesc head).code 13)
def isHead : Ref→Bool | .head _ => true | .line _ => false

theorem descriptor_runs (s : Mem) (ref : Ref) (origin : ℕ) (ptr : s.reg 0=.ptr origin) :
    let d := fresh s.heap
    (descriptor (isHead ref)).Runs s ⟨Function.update (Function.update s.reg 3 (.ptr d)) 5 (tagValue ref),
      s.heap.insert d (descRow origin (s.reg 1) (s.reg 2))⟩ 10 (s.size+1) := by
  let a := fresh s.heap
  let b : Mem := ⟨Function.update s.reg 3 (.ptr a),s.heap.insert a (fun _ => .nil)⟩
  have alloc : (Arena.blankPtr (R:=10) (F:=4) 3).Runs s b 1 (s.size+1) := Arena.blankPtr_runs s 3
  have ev : (initDesc (isHead ref)).exec b=some ⟨Function.update b.reg 5 (tagValue ref),s.heap.insert a (descRow origin (s.reg 1) (s.reg 2))⟩ := by
    cases ref <;> simp [initDesc,isHead,tagValue,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,ptr] <;>
      congr 2 <;> funext j <;> fin_cases j <;> rfl
  exact (Routine.seq_runs 13 alloc ((initDesc (isHead ref)).sound 13 ev).1).mono (by change 1+1+8≤10;decide) (max_le le_rfl alloc.output_size)

end DCH.IntervalTree.Registry.Native
