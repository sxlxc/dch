module

public import DCH.Merger.Machine.HandleIdentity
public import DCH.Merger.Machine.Rebase
import Mathlib.Tactic

/-! Set the edited side's source-shell pointer and backlink. Read the
opposite occurrence's caller base before retirement or reinsertion,
so that sharing across the two inputs cannot free a live caller point. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def editSide (d : Bool) (b : Fin 3) : Block (Fin 3) := match b.val with
  | 0 => ⟨[.clear 2,.put ⟨0,side d,1⟩],.equal 1 2 2 1⟩
  | 1 => ⟨[.put ⟨1,2,0⟩],.go 2⟩
  | _ => ⟨[],.stop⟩

def changed (h : Storage) (handle : ℕ) (d : Bool) (next : Option Cell) :=
  backlink (setField h handle (side d) (ptr (next.map Cell.addr))) handle next

theorem editSide_run (m : Memory) {handle old : ℕ} {o : Owners} (d : Bool) (next : Option Cell)
    (handleReg : m.regs 0=.ptr handle) (arg : m.regs 1=ptr (next.map Cell.addr))
    (field : Fields m.heap handle old o) (live : ∀ c, next=some c → c.addr∈m.heap.keys) :
    let n : Memory := {(m.set 2 .nil) with heap:=changed m.heap handle d next}
    Trace (machine (editSide d)) (state (editSide d) (entry (editSide d) 0) m) (state (editSide d) (entry (editSide d) 2) n)
      5 m.heap.keys.card ∧ Fields n.heap handle old (o.replace d next) ∧
      (∀ c, next=some c → FingerTree.Code.read n.heap c.addr 2=some (.ptr handle)) ∧ n.heap.keys=m.heap.keys := by
  obtain ⟨_,lk,_⟩ := fetch field.primary
  have alive : handle∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  let h := setField m.heap handle (side d) (ptr (next.map Cell.addr))
  let s := m.set 2 .nil
  let z : Memory := {s with heap:=h}
  have w := doWrite (src:=1) (field:=side d) s (show s.regs 0=.ptr handle by simpa [s,Memory.set,Function.update] using handleReg) alive
  have one : s.regs 1=ptr (next.map Cell.addr) := by simpa [s,Memory.set,Function.update] using arg
  rw [one] at w
  have body : runOps m ((editSide d) 0).ops=some z := by
    change runOps m [.clear 2,.put ⟨0,side d,1⟩]=some z
    simp [runOps,show (Op.clear 2).apply m=some s from rfl,w,z,h]
    rfl
  have start (t : Fin 3) (j : Jump.target ((editSide d) 0).jump z=some t) :=
    block (editSide d) (b:=0) (dst:=t) (m:=m) (n:=z) body j
  have hz : z.heap.keys=m.heap.keys := set_keys ..
  have untouched (f : Fin 9) (nf : f≠2) : FingerTree.Code.read (changed m.heap handle d next) handle f=FingerTree.Code.read h handle f :=
    backlink_other h _ _ _ _ (.inr nf)
  dsimp only
  refine ⟨?_,⟨?_,fun b => ?_⟩,?_,by simp [changed,backlink_keys,set_keys]⟩
  · cases eq : next with
    | none =>
      have go := start 2 (by simp [editSide,Jump.target,z,s,Memory.set,Function.update,arg,eq,ptr])
      simpa [z,h,eq,changed,backlink] using go.weaken (show ((editSide d) 0).ops.length+1≤5 by simp [editSide]) (by simp [editSide,Op.allocations])
    | some c =>
      have go := start 1 (by simp [editSide,Jump.target,z,s,Memory.set,Function.update,arg,eq,ptr])
      have set_ := doWrite (field:=2) (src:=0) z (show z.regs 1=.ptr c.addr by simp [z,s,Memory.set,Function.update,arg,eq,ptr])
        (hz ▸ live c eq)
      have r0 : z.regs 0=.ptr handle := by simpa [z,s,Memory.set,Function.update] using handleReg
      rw [r0] at set_
      have end_ := block (editSide d) (b:=1) (dst:=2) (m:=z) (n:={z with heap:=setField h c.addr 2 (.ptr handle)})
        (by simp [editSide,runOps,set_,z]) rfl
      simpa [z,h,eq,changed,backlink] using (go.then_ end_).weaken (show _≤5 by simp [editSide])
        (show _≤m.heap.keys.card by simp [editSide,Op.allocations,hz])
  · exact (untouched 0 (by decide)).trans ((read_set_other _ _ _ _ _ _ (.inr (by cases d <;> decide))).trans field.primary)
  · rw [untouched (side b) (by cases b <;> decide)]
    by_cases eq : b=d
    · subst b; simp [h,set_read alive]
    · have opp : b=(!d) := by cases b <;> cases d <;> simp_all
      rw [opp,Owners.opposite]
      exact (read_set_other _ _ _ _ _ _ (.inr (by cases d <;> decide))).trans (field.shell _)
  · intro c eq
    rw [eq]
    exact backlink_hit (by simp [set_keys,live c eq])

def protect (d : Bool) (b : Fin 3) : Block (Fin 3) := match b.val with
  | 0 => ⟨[.clear 2,.read 0 (side (!d)) 7],.equal 7 2 2 1⟩
  | 1 => ⟨[.read 7 0 7],.go 2⟩
  | _ => ⟨[],.stop⟩

theorem protect_run (m : Memory) {handle old : ℕ} {o : Owners} (d : Bool) (at_ : m.regs 0=.ptr handle)
    (field : Fields m.heap handle old o) (payload : ∀ c, o.atSide (!d)=some c → FingerTree.Code.read m.heap c.addr 0=some (.ptr c.base)) :
    ∃ n, Trace (machine (protect d)) (state (protect d) (entry (protect d) 0) m) (state (protect d) (entry (protect d) 2) n)
      5 m.heap.keys.card ∧ n.heap=m.heap ∧ n.regs 7=ptr ((o.atSide (!d)).map Cell.base) ∧
      ∀ i : Fin 10, i≠2 → i≠7 → n.regs i=m.regs i := by
  let s := m.set 2 .nil
  let z := s.set 7 (ptr ((o.atSide (!d)).map Cell.addr))
  have r : (Op.read 0 (side (!d)) 7).apply s=some z := doRead s (by simpa [s,Memory.set,Function.update] using at_) (field.shell _)
  have init (t : Fin 3) (j : Jump.target ((protect d) 0).jump z=some t) :=
    block (protect d) (b:=0) (dst:=t) (m:=m) (n:=z) (by simp [protect,runOps,show (Op.clear 2).apply m=some s from rfl,r]) j
  cases eq : o.atSide (!d) with
  | none =>
    have run := init 2 (by simp [protect,Jump.target,z,s,Memory.set,Function.update,ptr,eq])
    exact ⟨z,run.weaken (by simp [protect]) (by simp [protect,Op.allocations]),rfl,by simp [z,Memory.set,eq,ptr],
      fun i x y => by simp [z,s,Memory.set,Function.update,x,y]⟩
  | some c =>
    have run := init 1 (by simp [protect,Jump.target,z,s,Memory.set,Function.update,ptr,eq])
    have rec_ := doRead (dst:=7) z (show z.regs 7=.ptr c.addr by simp [z,Memory.set,eq,ptr]) (payload c eq)
    let n := z.set 7 (.ptr c.base)
    have last := block (protect d) (b:=1) (dst:=2) (m:=z) (n:=n) (by simp [protect,runOps,rec_,n]) rfl
    exact ⟨n,(run.then_ last).weaken (by simp [protect]) (by simp [protect,Op.allocations,z,s,Memory.set]),
      rfl,by simp [n,Memory.set,ptr],fun i x y => by simp [n,z,s,Memory.set,Function.update,x,y]⟩

end DCH.Merger.Physical.SharedHandle
