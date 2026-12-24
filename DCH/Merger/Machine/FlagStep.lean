module

public import DCH.Merger.Machine.VisibleFlags
import Mathlib.Tactic

/-! Iteration of the two-source publication code. Every test reads the
stable handle reached from the current physical source shell. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.VisibleFlags
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice MarkStorage
open Publish (Allocated)

def blocks (b : Fin 5) : Block (Fin 5) :=
  match b.val with
  | 0 => ⟨[],.equal 0 3 4 1⟩
  | 1 => ⟨[.read 0 2 4,.read 4 8 9,.read 4 2 5],.equal 5 4 3 2⟩
  | 2 => ⟨[.put ⟨4,2,4⟩,.allocate 6,.put ⟨6,0,4⟩,.put ⟨6,1,2⟩,.copy 6 2],.go 3⟩
  | 3 => ⟨[.read 0 7 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 5) (m : Memory) := state blocks (entry blocks b) m
def pointAt (m : Memory) (z : Row) (dir : ℕ) :=
  ((m.set 4 (.ptr z.handle)).set 9 (.ptr dir)).set 5 (word z)

def published (m : Memory) (z : Row) : Memory :=
  let k := {m with heap:=mark m.heap z.handle}
  let rec_ : Fin 9 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr z.handle)) 1 (m.regs 2)
  ⟨Function.update (Function.update m.regs 6 (.ptr k.fresh)) 2 (.ptr k.fresh),k.heap.insert k.fresh rec_⟩

theorem probe (m : Memory) (z : Row) (dir : ℕ) (sh : FingerTree.Code.read m.heap z.shell 2=some (.ptr z.handle))
    (directory : FingerTree.Code.read m.heap z.handle 8=some (.ptr dir))
    (flag : FingerTree.Code.read m.heap z.handle 2=some (word z)) (pos : m.regs 0=.ptr z.shell) (null : m.regs 3=.nil) :
    Trace (machine blocks) (At 0 m) (At (if z.seen then 3 else 2) (pointAt m z dir)) 5 m.heap.keys.card := by
  obtain ⟨sr,lk,sh⟩ := fetch sh
  obtain ⟨hr,lh,hd⟩ := fetch directory
  have hf : hr 2=word z := by simpa [FingerTree.Code.read,lh] using flag
  have first := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,pos,null])
  have next := block blocks (b:=1) (dst:=if z.seen then 3 else 2) (m:=m) (n:=pointAt m z dir)
    (by simp [blocks,runOps,Op.apply,pointAt,Memory.set,Function.update,pos,lk,sh,lh,hd,hf])
    (by cases eq : z.seen <;> simp [blocks,Jump.target,pointAt,word,Memory.set,Function.update,eq])
  simpa [blocks,Op.allocations] using first.then_ next

theorem publish {N} {code : Link.Bytecode N} {start : Fin N} (z : Row) (m : Memory) (base : Storage) (ids xs : List ℕ)
    (al : Allocated base m.heap ids) (nodes : Nodes (standard code start) m.heap (m.regs 2) ids xs)
    (live : z.handle∈base.keys) (handle : m.regs 4=.ptr z.handle) :
    let v := published m z
    Trace (machine blocks) (At 2 m) (At 3 v) 6 (m.heap.keys.card+1) ∧
    ∃ nids, Allocated (mark base z.handle) v.heap nids ∧ Nodes (standard code start) v.heap (v.regs 2) nids (z.handle::xs) ∧
      ∀ i : Fin 10, i≠2 → i≠6 → v.regs i=m.regs i := by
  dsimp only
  obtain ⟨r,lb⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have lk := al.lookup lb
  let k := {m with heap:=mark m.heap z.handle}
  let rec_ : Fin 9 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr z.handle)) 1 (m.regs 2)
  let v := published m z
  have step := block blocks (b:=2) (dst:=3) (m:=m) (n:=v)
    (by simp [blocks,runOps,Op.apply,change,v,published,mark,setField,lk,handle,Function.update,Finmap.insert_insert]) rfl
  have extended := Extends.insert k.heap k.fresh rec_ k.fresh_absent
  have alloc := MarkStorage.allocated al z.handle live
  have prior : Nodes (standard code start) k.heap (m.regs 2) ids xs := MarkStorage.nodes nodes z.handle
  refine ⟨by simpa [blocks,Op.allocations] using step,k.fresh::ids,.push alloc _ _ k.fresh_absent,?_,?_⟩
  · change Nodes (standard code start) (k.heap.insert k.fresh rec_) (.ptr k.fresh) (k.fresh::ids) (z.handle::xs)
    apply Nodes.cons (record:=rec_) (by simp) (by change rec_ 0=_; simp [rec_,Function.update])
    change Nodes (standard code start) _ (rec_ 1) ids xs
    simpa [rec_] using RangeOutput.list_extends extended prior
  · intro i h2 h6
    simp [published,Function.update,h2,h6]

theorem advance (m : Memory) (z : Row) (x : Word) (pos : m.regs 0=.ptr z.shell) (ptr : FingerTree.Code.read m.heap z.shell 7=some x) :
    Trace (machine blocks) (At 3 m) (At 0 (m.set 0 x)) 2 m.heap.keys.card := by
  obtain ⟨row,lk,got⟩ := fetch ptr
  have step := block blocks (b:=3) (dst:=0) (m:=m) (n:=m.set 0 x)
    (by simp [blocks,runOps,Op.apply,Memory.set,pos,lk,got]) rfl
  simpa [blocks,Op.allocations] using step

end DCH.Merger.Physical.VisibleFlags
