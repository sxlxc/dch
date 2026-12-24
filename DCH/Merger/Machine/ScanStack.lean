module

public import DCH.Merger.Machine.ScanBranch
import Mathlib.Tactic

/-! Each physical iteration keeps, discards, or pops a genuine locator
cell according to the three cases of the geometric stack scan. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.ScanMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def push (p : Cell) : List Cell → List Cell
  | [] => [p]
  | q::qs => match Scan.action p.point q.point (qs.map Cell.point) with
    | .keep => p::q::qs
    | .dropNew => q::qs
    | .dropHead => push p qs

theorem push_points (p : Cell) (xs : List Cell) :
    (push p xs).map Cell.point = (Scan.push p.point (xs.map Cell.point)).1 := by
  induction xs with
  | nil => rfl
  | cons q qs ih => cases eq : Scan.action p.point q.point (qs.map Cell.point) <;> simp [push,Scan.push,eq,ih]

theorem push_sub (p : Cell) (xs : List Cell) : push p xs ⊆ p::xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons q qs ih =>
    unfold push
    split
    · exact List.Subset.refl _
    · exact List.subset_cons_self ..
    · exact fun _ h => (List.mem_cons.mp (ih h)).elim (fun e => e ▸ List.mem_cons_self) (fun mem => .tail _ (.tail _ mem))

structure Pushed (p : Cell) (ps old : List Cell) (m n : Memory) : Prop where
  trace : Run 1 0 m n (24*(Scan.push p.point (old.map Cell.point)).2)
  frame : Preserves m.heap n.heap 5
  pending : n.regs 0 = head ps
  top : n.regs 1 = head (push p old)
  null : n.regs 2 = .nil
  stack : Chain n.heap 5 (push p old)
  outside : ∀ i,i≠p.addr → n.heap.lookup i=m.heap.lookup i

private theorem keep {p : Cell} {ps stack : List Cell} {m : Memory} (s : Chain m.heap 6 (p::ps))
    (c : Chain m.heap 5 stack) (cur : m.regs 0=.ptr p.addr) (top : m.regs 1=head stack) (null : m.regs 2=.nil)
    (fresh : p.addr ∉ stack.map Cell.addr) :
    ∃ n, Run 6 0 m n 4 ∧ (∀ i,i≠p.addr → n.heap.lookup i=m.heap.lookup i) ∧ Preserves m.heap n.heap 5 ∧ n.regs 0=head ps ∧ n.regs 1=.ptr p.addr ∧
      n.regs 2=.nil ∧ Chain n.heap 5 (p::stack) := by
  obtain ⟨r,lk,base,next,point,_⟩ := s
  let row := Function.update r 5 (head stack)
  let heap := m.heap.insert p.addr row
  let n : Memory := ⟨Function.update (Function.update m.regs 1 (.ptr p.addr)) 0 (head ps),heap⟩
  have seg := block blocks (b:=6) (dst:=0) (m:=m) (n:=n)
    (by simp [blocks,runOps,Op.apply,change,cur,top,lk,row,heap,n,Function.update,next]) rfl
  refine ⟨n,by simpa [blocks,Op.allocations] using seg,fun _ hi => Finmap.lookup_insert_of_ne _ hi,Preserves.edit lk _ _,by simp [n],
    by simp [n,Function.update],by simp [n,Function.update,null],row,by simp [n,heap],
    by simpa [row,Function.update] using base,by simp [row],
      point.edit lk (f:=5) (by decide) (by decide) _,c.edit lk (j:=5) (by decide) (by decide) (.inr fresh) _⟩

private theorem skip {p : Cell} {ps : List Cell} {m : Memory} (s : Chain m.heap 6 (p::ps))
    (cur : m.regs 0=.ptr p.addr) :
    ∃ n, Run 7 0 m n 2 ∧ n.heap=m.heap ∧ n.regs 0=head ps ∧ n.regs 1=m.regs 1 ∧ n.regs 2=m.regs 2 := by
  obtain ⟨r,lk,_,next,_,_⟩ := s
  let n := Memory.set m 0 (head ps)
  have seg := block blocks (b:=7) (dst:=0) (m:=m) (n:=n)
    (by simp [blocks,runOps,Op.apply,cur,lk,next,n,Memory.set]) rfl
  exact ⟨n,by simpa [blocks,Op.allocations] using seg,rfl,by simp [n,Memory.set],
    by simp [n,Memory.set,Function.update],by simp [n,Memory.set,Function.update]⟩

private theorem pop {q : Cell} {qs : List Cell} {m : Memory} (s : Chain m.heap 5 (q::qs))
    (cur : m.regs 1=.ptr q.addr) :
    ∃ n, Run 8 1 m n 2 ∧ n.heap=m.heap ∧ n.regs 1=head qs ∧ n.regs 0=m.regs 0 ∧ n.regs 2=m.regs 2 := by
  obtain ⟨r,lk,_,next,_,_⟩ := s
  let n := Memory.set m 1 (head qs)
  have seg := block blocks (b:=8) (dst:=1) (m:=m) (n:=n)
    (by simp [blocks,runOps,Op.apply,cur,lk,next,n,Memory.set]) rfl
  exact ⟨n,by simpa [blocks,Op.allocations] using seg,rfl,by simp [n,Memory.set],
    by simp [n,Memory.set,Function.update],by simp [n,Memory.set,Function.update]⟩

theorem push_run (p : Cell) (ps old : List Cell) (m : Memory) (s : Chain m.heap 6 (p::ps))
    (c : Chain m.heap 5 old) (cur : m.regs 0=.ptr p.addr) (top : m.regs 1=head old) (null : m.regs 2=.nil)
    (fresh : p.addr ∉ old.map Cell.addr) : ∃ n, Pushed p ps old m n := by
  induction old generalizing m with
  | nil =>
    have test := block blocks (b:=1) (dst:=6) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,top,head,null])
    obtain ⟨n,st,kept,f,next,up,zero,stack⟩ := keep s c cur top null fresh
    have run := compose (show Run 1 6 m m 1 by simpa [blocks] using test) st rfl
    exact ⟨n,⟨run.weaken (by simp [Scan.push]) le_rfl,f,next,up,zero,stack,kept⟩⟩
  | cons q qs ih =>
    obtain ⟨t,pick,same⟩ := branch s c cur top null
    have input : Chain t.heap 6 (p::ps) := same.heap ▸ s
    have stack : Chain t.heap 5 (q::qs) := same.heap ▸ c
    have pc := (same.regs 0 (by decide)).trans cur
    have sc := (same.regs 1 (by decide)).trans top
    have zero := (same.regs 2 (by decide)).trans null
    have keys := congrArg Finmap.keys same.heap
    cases e : Scan.action p.point q.point (qs.map Cell.point) with
    | keep =>
      rw [e] at pick
      obtain ⟨n,out,kept,frame,next,up,nz,ns⟩ := keep input stack pc sc zero fresh
      have tr := compose pick out keys
      refine ⟨n,⟨by simpa [Scan.push,e] using tr,same.heap ▸ frame,next,by simpa [push,e,head] using up,nz,by simpa [push,e] using ns,fun i hi => (kept _ hi).trans (congrArg (Finmap.lookup i) same.heap)⟩⟩
    | dropNew =>
      rw [e] at pick
      obtain ⟨n,out,heap,next,up,nz⟩ := skip input pc
      have eq := heap.trans same.heap
      have tr := compose pick out keys
      refine ⟨n,⟨by simpa [Scan.push,e] using tr.weaken (show 20+2≤24 by decide) le_rfl,eq ▸ .refl _ _,
        next,by simpa [push,e] using up.trans sc,nz.trans zero,by simpa [push,e,eq] using c,fun i _ => congrArg (Finmap.lookup i) eq⟩⟩
    | dropHead =>
      rw [e] at pick
      obtain ⟨n,out,heap,nt,nc,nz⟩ := pop stack sc
      have eq := heap.trans same.heap
      obtain ⟨z,done_⟩ := ih n (eq ▸ s) (eq ▸ c.tail) (nc.trans pc) nt (nz.trans zero)
        (fun h => fresh (.tail _ h))
      have tr := compose (compose pick out keys) done_.trace (congrArg Finmap.keys eq)
      refine ⟨z,⟨?_,eq ▸ done_.frame,done_.pending,by simpa [push,e] using done_.top,done_.null,by simpa [push,e] using done_.stack,fun i hi => (done_.outside _ hi).trans (congrArg (Finmap.lookup i) eq)⟩⟩
      simp only [List.map_cons,Scan.push,e]
      exact tr.weaken (by omega) le_rfl

end DCH.Merger.Physical.ScanMachine
