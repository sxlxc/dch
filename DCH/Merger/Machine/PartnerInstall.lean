module

public import DCH.Merger.Machine.PartnerStreamScan
public import DCH.Merger.Machine.Fragment
import Mathlib.Tactic

/-! Register a new occurrence using its computed opposite-shell pointer.
A collision reuses the opposite public handle, caller base and historical
visibility mark. A coordinate absent on the opposite side gets a new
unmarked handle. No search is used in either registration branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Register
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def owners (d : Bool) (q : Cell) (y : Option Cell) : Owners := if d then ⟨y,some q⟩ else ⟨some q,y⟩
def args (d : Bool) : List Op := if d then [.copy 0 1,.clear 0] else [.clear 1]
def argument (d : Bool) (m : Memory) := if d then (m.set 1 (m.regs 0)).set 0 .nil else m.set 1 .nil
def blocks (d : Bool) (b : Fin 4) : Block (Fin 4) := match b.val with
  | 0 => ⟨[.read 0 5 1,.clear 2],.equal 1 2 1 2⟩
  | 1 => ⟨args d ++ allocateOps (!d) d,.go 3⟩
  | 2 => ⟨[.read 1 2 7,.put ⟨7,side d,0⟩,.put ⟨0,2,7⟩],.go 3⟩
  | _ => ⟨[],.stop⟩

def fragment (d : Bool) : Fragment := ⟨_,instruction (blocks d),entry _ 0,entry _ 3,
  Flow.halt _ (b:=3) rfl rfl ⟨fun _ => .nil,∅⟩⟩

def loaded (m : Memory) (opt : Option Cell) := (m.set 1 (ptr (opt.map Cell.addr))).set 2 .nil

theorem enter (d : Bool) (m : Memory) {q : Cell} {opt : Option Cell} (at_ : m.regs 0=.ptr q.addr)
    (found : FingerTree.Code.read m.heap q.addr 5=some (ptr (opt.map Cell.addr))) :
    let s := loaded m opt
    Trace (machine (blocks d)) (state _ (entry _ 0) m) (state _ (entry _ (if opt.isSome then 2 else 1)) s) 3 m.heap.keys.card := by
  have read_ := doRead (dst:=1) m at_ found
  have tr := block (blocks d) (b:=0) (dst:=if opt.isSome then 2 else 1) (m:=m) (n:=loaded m opt)
    (by simp [blocks,runOps,read_,loaded];rfl) (by cases opt <;> simp [blocks,Jump.target,loaded,Memory.set,Function.update,ptr])
  simpa [blocks,Op.allocations] using tr

structure Entry (h : Storage) (d : Bool) (dir : ℕ) (p : Point) (q : Cell) (a : ℕ) (mark : Word) : Prop where
  valid : Valid h a p q.base (owners (!d) q none)
  backlink : FingerTree.Code.read h q.addr 2=some (.ptr a)
  parent : FingerTree.Code.read h a 8=some (.ptr dir)
  marked : FingerTree.Code.read h a 2=some mark

structure Installed (h : Storage) (d : Bool) (dir : ℕ) (q : Cell) (other : Option Cell) (a base : ℕ) (mark : Word) : Prop where
  valid : Valid h a q.point base (owners d q other)
  back : Backlinks h a (owners d q other)
  parent : FingerTree.Code.read h a 8=some (.ptr dir)
  marked : FingerTree.Code.read h a 2=some mark
  freshFields : other=none → ∀ f : Fin 9, f∈[1,5,6,7] → FingerTree.Code.read h a f=some .nil

theorem fresh (d : Bool) (m : Memory) {dir : ℕ} {q : Cell} (at_ : m.regs 0=.ptr q.addr) (parent : m.regs 9=.ptr dir)
    (found : FingerTree.Code.read m.heap q.addr 5=some .nil) (data : HasPayload m.heap q) :
    let s := loaded m none
    let t := argument d s
    let n := made t q.base dir (owners d q none)
    (fragment d).Runs m n 14 (m.heap.keys.card+1) ∧ Installed n.heap d dir q none m.fresh q.base .nil ∧
    n.heap.keys=insert m.fresh m.heap.keys ∧ n.regs 7=.ptr m.fresh ∧ n.regs 8=m.regs 8 ∧ n.regs 9=m.regs 9 := by
  let s := loaded m none
  let t := argument d s
  let o := owners d q none
  have start := enter d m (q:=q) (opt:=none) at_ found
  have rx : t.regs 0=ptr (o.left.map Cell.addr) := by cases d <;> simp [t,s,o,argument,loaded,owners,Memory.set,Function.update,ptr,at_]
  have ry : t.regs 1=ptr (o.right.map Cell.addr) := by cases d <;> simp [t,s,o,argument,loaded,owners,Memory.set,Function.update,ptr,at_]
  have dir_ : t.regs 9=.ptr dir := by cases d <;> simp [t,s,argument,loaded,Memory.set,Function.update,parent]
  have heap : t.heap=m.heap := by cases d <;> rfl
  have own : o.left.or o.right=some q := by cases d <;> rfl
  have rows : HasRows t.heap q.point o := by
    intro b v occ
    have eq : v=q := by cases d <;> cases b <;> simp_all [o,owners,Owners.atSide]
    exact ⟨eq ▸ rfl,eq ▸ heap ▸ data⟩
  have prep : runOps s (args d)=some t := by cases d <;> rfl
  have alloc := allocate_eval t rx ry dir_ own (fun b v hv => (rows b v hv).2.1)
  have body : runOps s ((blocks d) 1).ops=some (made t q.base dir o) := by
    change runOps s (args d++allocateOps (!d) d)=_
    have eq : o.left.isSome=(!d) ∧ o.right.isSome=d := by cases d <;> exact ⟨rfl,rfl⟩
    rw [run_append,prep];simpa only [eq.1,eq.2,Option.bind_some] using alloc
  have last := block (blocks d) (b:=1) (dst:=3) (m:=s) (n:=made t q.base dir o) body rfl
  have first : Trace (machine (blocks d)) (state _ (entry _ 0) m) (state _ (entry _ 1) s) 3 m.heap.keys.card := start
  have span := first.then_ last
  have result_ := allocated_identity t (dir:=dir) rows own
  have fr : t.fresh=m.fresh := by simp [Memory.fresh,heap]
  refine ⟨span.weaken ?_ ?_,?_,?_,?_,?_,?_⟩
  · cases d <;> decide
  · cases d <;> simp [blocks,args,allocateOps,backCode,Op.allocations,s,loaded,Memory.set]
  · rw [←fr]
    refine ⟨result_.1,result_.2.1,result_.2.2.1,result_.2.2.2,?_⟩
    intro _ f hf
    change FingerTree.Code.read (backlink (backlink _ _ o.left) _ o.right) t.fresh f=some .nil
    have ne : f≠2 := by intro eq;subst f;simp at hf
    rw [backlink_other _ _ _ _ _ (.inr ne),backlink_other _ _ _ _ _ (.inr ne)]
    change FingerTree.Code.read (t.heap.insert t.fresh (handleRow q.base dir o)) t.fresh f=some .nil
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp [FingerTree.Code.read,handleRow,Function.update]
  · change (made t q.base dir o).heap.keys=_
    simp [made,backlink_keys,insertKeys,fr,heap]
  · exact congrArg Word.ptr fr
  · cases d <;> simp [made,argument,loaded,Memory.set,Function.update]
  · cases d <;> simp [made,argument,loaded,Memory.set,Function.update]

end DCH.Merger.Physical.SharedHandle.Register
