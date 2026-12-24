module

public import DCH.Merger.Machine.HandleFields
import Mathlib.Tactic

/-! Allocate a single stable handle for one or both coordinate occurrences.
Source shells retain their original caller bases and gain a backlink.
The input masks are the three outcomes of ordered coordinate alignment. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def backlink (h : Storage) (handle : ℕ) : Option Cell → Storage
  | none => h
  | some q => setField h q.addr 2 (.ptr handle)

def backCode (shell : Fin 10) (present : Bool) : List Op := if present then [.put ⟨shell,2,7⟩] else []

def allocateOps (left right : Bool) : List Op :=
  [.read (if left then 0 else 1) 0 5,.allocate 7,.put ⟨7,0,5⟩,.put ⟨7,3,0⟩,.put ⟨7,4,1⟩,.put ⟨7,8,9⟩] ++
    (backCode 0 left ++ backCode 1 right)

def allocate (left right : Bool) (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨allocateOps left right,.go 1⟩ else ⟨[],.stop⟩

def handleRow (base dir : ℕ) (o : Owners) : Fin 9 → Word :=
  Function.update (Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr base))
    3 (ptr (o.left.map Cell.addr))) 4 (ptr (o.right.map Cell.addr))) 8 (.ptr dir)

def made (m : Memory) (base dir : ℕ) (o : Owners) : Memory :=
  ⟨Function.update (Function.update m.regs 5 (.ptr base)) 7 (.ptr m.fresh),
    backlink (backlink (m.heap.insert m.fresh (handleRow base dir o)) m.fresh o.left) m.fresh o.right⟩

theorem backlink_keys (h : Storage) (a : ℕ) (o : Option Cell) : (backlink h a o).keys=h.keys := by
  cases o <;> simp [backlink,set_keys]

theorem backlink_other (h : Storage) (a : ℕ) (o : Option Cell) (i : ℕ) (f : Fin 9)
    (safe : (∀ v, o=some v → i≠v.addr) ∨ f≠2) : FingerTree.Code.read (backlink h a o) i f=FingerTree.Code.read h i f := by
  cases o with
  | none => rfl
  | some v => exact read_set_other _ _ _ _ _ _ (safe.imp_left (fun k => k v rfl))

private theorem backCode_eval (m : Memory) (a : ℕ) (o : Option Cell) (shell : Fin 10)
    (hd : m.regs 7=.ptr a) (sh : m.regs shell=ptr (o.map Cell.addr))
    (live : ∀ c, o=some c → c.addr∈m.heap.keys) :
    runOps m (backCode shell o.isSome)=some {m with heap:=backlink m.heap a o} := by
  cases o with
  | none => rfl
  | some c =>
    have at_ : m.regs shell=.ptr c.addr := sh
    have w := doWrite (src:=7) (field:=2) m at_ (live c rfl)
    rw [hd] at w
    simp [backCode,runOps,w,backlink]

theorem allocate_eval (m : Memory) {dir : ℕ} {o : Owners} {c : Cell}
    (lhs : m.regs 0=ptr (o.left.map Cell.addr)) (rhs : m.regs 1=ptr (o.right.map Cell.addr)) (parent : m.regs 9=.ptr dir)
    (selected : o.left.or o.right=some c)
    (payload : ∀ d q, o.atSide d=some q → FingerTree.Code.read m.heap q.addr 0=some (.ptr q.base)) :
    runOps m (allocateOps o.left.isSome o.right.isSome)=some (made m c.base dir o) := by
  have source : m.regs (if o.left.isSome then 0 else 1)=.ptr c.addr := by
    cases hl : o.left with
    | none => have hr : o.right=some c := by simpa [hl] using selected
              simpa [hl,hr,ptr] using rhs
    | some v => obtain rfl : v=c := by simpa [hl] using selected
                simpa [hl,ptr] using lhs
  have val_ : FingerTree.Code.read m.heap c.addr 0=some (.ptr c.base) := by
    cases hl : o.left with
    | none => exact payload true c (by simpa [Owners.atSide,hl] using selected)
    | some v => obtain rfl : v=c := by simpa [hl] using selected
                exact payload false v (by simpa [Owners.atSide] using hl)
  let z : Memory := ⟨Function.update (Function.update m.regs 5 (.ptr c.base)) 7 (.ptr m.fresh),m.heap.insert m.fresh (handleRow c.base dir o)⟩
  have prefix_ :
      runOps m [.read (if o.left.isSome then 0 else 1) 0 5,.allocate 7,.put ⟨7,0,5⟩,.put ⟨7,3,0⟩,.put ⟨7,4,1⟩,.put ⟨7,8,9⟩]=some z := by
    obtain ⟨row,lk,sv⟩ := fetch val_
    simp [runOps,Op.apply,change,source,lk,sv,Function.update,lhs,rhs,parent,Memory.fresh,z,handleRow]
  have seven : z.regs 7=.ptr m.fresh := by simp [z]
  have exists_ (d : Bool) (q : Cell) (at_ : o.atSide d=some q) : q.addr∈z.heap.keys := by
    obtain ⟨_,hk,_⟩ := fetch (payload d q at_)
    exact (Extends.insert _ _ _ m.fresh_absent).keys (Finmap.mem_of_lookup_eq_some hk)
  have left := backCode_eval z m.fresh o.left 0 seven (by simpa [z,Function.update] using lhs)
    (fun q h => exists_ false q h)
  let w : Memory := {z with heap:=backlink z.heap m.fresh o.left}
  have right := backCode_eval w m.fresh o.right 1 seven (by simpa [w,z,Function.update] using rhs)
    (fun q h => by simpa [w,backlink_keys] using exists_ true q h)
  rw [allocateOps,run_append,prefix_]
  simp only [Option.bind_some,run_append,left]
  exact right

theorem allocate_run (m : Memory) {dir : ℕ} {o : Owners} {c : Cell}
    (lhs : m.regs 0=ptr (o.left.map Cell.addr)) (rhs : m.regs 1=ptr (o.right.map Cell.addr)) (parent : m.regs 9=.ptr dir)
    (selected : o.left.or o.right=some c)
    (payload : ∀ d q, o.atSide d=some q → FingerTree.Code.read m.heap q.addr 0=some (.ptr q.base)) :
    let code := allocate o.left.isSome o.right.isSome
    let n := made m c.base dir o
    Trace (machine code) (state code (entry code 0) m) (state code (entry code 1) n) 9 (m.heap.keys.card+1) ∧
      n.heap.keys=insert m.fresh m.heap.keys ∧ n.regs 7=.ptr m.fresh := by
  have body := allocate_eval m lhs rhs parent selected payload
  have step_ := block (allocate o.left.isSome o.right.isSome) (b:=0) (dst:=1) (m:=m) (n:=made m c.base dir o)
    (by simpa [allocate] using body) rfl
  refine ⟨step_.weaken ?_ ?_,by simp [made,backlink_keys,insertKeys],by simp [made]⟩ <;>
    cases o.left.isSome <;> cases o.right.isSome <;> simp [allocate,allocateOps,backCode,Op.allocations]

end DCH.Merger.Physical.SharedHandle
