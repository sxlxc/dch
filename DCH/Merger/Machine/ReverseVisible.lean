module

public import DCH.Merger.Machine.UnionScan
import Mathlib.Tactic

/-! Reverse-thread the visible stack for publication while preserving its
ascending links and both original sources. The entry takes the stack in
register one and initializes its own scratch registers. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open PointerMachine FingerTree.Code FingerTree.Code.Flow

private theorem chain_length {h f xs ys} (a : Chain h f xs) (b : Chain h f ys) (e : head xs=head ys) :
    xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [head]
  | cons q qs ih =>
    cases ys with
    | nil => simp [head] at e
    | cons p ps =>
      obtain ⟨r,look,_,next,_,tail⟩ := a
      obtain ⟨r',look',_,next',_,tail'⟩ := b
      have eq : q.addr=p.addr := by simpa [head] using e
      rw [eq,look'] at look
      obtain rfl := Option.some.inj look
      simp only [List.length_cons,Nat.add_left_inj]
      exact ih tail tail' (next.symm.trans next')

theorem Chain.nodup {h f xs} (a : Chain h f xs) : (xs.map Cell.addr).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons q qs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih a.tail⟩
    intro mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    obtain ⟨pre,post,cut⟩ := List.append_of_mem hb
    have drop {w v : List Cell} (s : Chain h f (w++v)) : Chain h f v := by
      induction w with
      | nil => exact s
      | cons x rest keep => exact keep s.tail
    have tail : Chain h f (b::post) := drop (w:=pre) (cut ▸ a.tail)
    have len := chain_length a tail (by simp [head,eq])
    simp [cut] at len
    omega

namespace ReverseMachine
def blocks (b : Fin 5) : Block (Fin 5) :=
  match b.val with
  | 0 => ⟨[.copy 1 0,.clear 1,.clear 2,.clear 3],.go 1⟩
  | 1 => ⟨[],.equal 0 3 3 2⟩
  | 2 => ⟨[.put ⟨0,7,1⟩,.copy 0 1,.read 0 5 0],.go 1⟩
  | 3 => ⟨[.copy 1 0,.clear 1],.go 4⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 5) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 5) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

theorem loop_framed (xs acc : List Cell) (m : Memory) (chain : Chain m.heap 5 xs) (out : Chain m.heap 7 acc)
    (cur : m.regs 0=head xs) (top : m.regs 1=head acc) (empty : m.regs 2=.nil) (null : m.regs 3=.nil)
    (unique : ((xs++acc).map Cell.addr).Nodup) :
    ∃ n, Run 1 4 m n (5*xs.length+4) ∧ (∀ i,i∉xs.map Cell.addr → n.heap.lookup i=m.heap.lookup i) ∧ Preserves m.heap n.heap 7 ∧
      n.regs 0=head (xs.reverse++acc) ∧ n.regs 1=.nil ∧ n.regs 2=.nil ∧ n.regs 3=.nil ∧ Chain n.heap 7 (xs.reverse++acc) := by
  induction xs generalizing acc m with
  | nil =>
    let n : Memory := ⟨Function.update (Function.update m.regs 0 (head acc)) 1 .nil,m.heap⟩
    have e := block blocks (b:=1) (dst:=3) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    have f := block blocks (b:=3) (dst:=4) (m:=m) (n:=n) (by simp [blocks,runOps,Op.apply,n,top]) rfl
    exact ⟨n,by simpa [blocks,Op.allocations] using e.then_ f,fun _ _ => rfl,.refl _ _,by simp [n,Function.update],
      by simp [n],by simp [n,Function.update,empty],by simp [n,Function.update,null],by simpa [n] using out⟩
  | cons p ps ih =>
    obtain ⟨r,lk,base,next,b,rest⟩ := chain
    let row := Function.update r 7 (head acc)
    let heap := m.heap.insert p.addr row
    let t : Memory := ⟨Function.update (Function.update m.regs 1 (.ptr p.addr)) 0 (head ps),heap⟩
    have enter := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    have write := block blocks (b:=2) (dst:=1) (m:=m) (n:=t)
      (by simp [blocks,runOps,Op.apply,change,cur,head,lk,top,row,heap,t,Function.update,next]) rfl
    have prior : Run 1 1 m t 5 := by simpa [blocks,Op.allocations] using enter.then_ write
    have frame : Preserves m.heap t.heap 7 := Preserves.edit lk 7 _
    have no : p.addr ∉ (ps++acc).map Cell.addr := (List.nodup_cons.mp unique).1
    have fresh : p.addr ∉ acc.map Cell.addr := fun h => no (by simp [h])
    have whole : Chain t.heap 7 (p::acc) := ⟨row,by simp [t,heap],by simpa [row,Function.update] using base,
      by simp [row],b.edit lk (f:=7) (by decide) (by decide) _,out.edit lk (j:=7) (by decide) (by decide) (.inr fresh) _⟩
    have perm : (p::ps++acc).Perm (ps++p::acc) := List.perm_middle.symm
    obtain ⟨z,run,outside,final_,a,c,e,n,s⟩ := ih (p::acc) t (frame.chain (by decide) (by decide) (by decide) rest) whole
      (by simp [t]) (by simp [t,Function.update,head]) (by simp [t,Function.update,empty])
      (by simp [t,Function.update,null]) ((perm.map Cell.addr).nodup_iff.mp unique)
    exact ⟨z,by simpa [←frame.1,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using prior.then_ run,
      fun i hi => (outside _ (fun mem => hi (.tail _ mem))).trans (Finmap.lookup_insert_of_ne _ (fun eq => hi (List.mem_cons.mpr (.inl eq)))),
      frame.trans final_,by simpa using a,c,e,n,by simpa using s⟩

theorem loop (xs acc : List Cell) (m : Memory) (chain : Chain m.heap 5 xs) (out : Chain m.heap 7 acc)
    (cur : m.regs 0=head xs) (top : m.regs 1=head acc) (empty : m.regs 2=.nil) (null : m.regs 3=.nil)
    (unique : ((xs++acc).map Cell.addr).Nodup) :
    ∃ n, Run 1 4 m n (5*xs.length+4) ∧ Preserves m.heap n.heap 7 ∧
      n.regs 0=head (xs.reverse++acc) ∧ n.regs 1=.nil ∧ n.regs 2=.nil ∧ n.regs 3=.nil ∧ Chain n.heap 7 (xs.reverse++acc) := by
  obtain ⟨n,go,_,rest⟩ := loop_framed xs acc m chain out cur top empty null unique
  exact ⟨n,go,rest⟩

theorem run_framed (xs : List Cell) (m : Memory) (chain : Chain m.heap 5 xs) (top : m.regs 1=head xs) :
    ∃ n, Run 0 4 m n (5*xs.length+9) ∧ Preserves m.heap n.heap 7 ∧ n.regs 0=head xs.reverse ∧
      n.regs 1=.nil ∧ n.regs 2=.nil ∧ n.regs 3=.nil ∧ Chain n.heap 7 xs.reverse ∧
      ∀ i,i∉xs.map Cell.addr → n.heap.lookup i=m.heap.lookup i := by
  let t : Memory := ⟨Function.update (Function.update (Function.update (Function.update m.regs 0 (head xs)) 1 .nil) 2 .nil) 3 .nil,m.heap⟩
  have enter := block blocks (b:=0) (dst:=1) (m:=m) (n:=t) (by simp [blocks,runOps,Op.apply,t,top]) rfl
  obtain ⟨n,tail,saved,f,p,q,e,z,h⟩ := loop_framed xs [] t chain trivial (by simp [t,Function.update]) (by simp [t,Function.update,head])
    (by simp [t,Function.update]) (by simp [t]) (by simpa using chain.nodup)
  have start : Run 0 1 m t 5 := by simpa [blocks,Op.allocations] using enter
  have total := start.then_ tail
  exact ⟨n,by simpa only [show 5+(5*xs.length+4)=5*xs.length+9 by omega,show t.heap=m.heap from rfl,max_self] using total,
    f,by simpa using p,q,e,z,by simpa using h,saved⟩

theorem run (xs : List Cell) (m : Memory) (chain : Chain m.heap 5 xs) (top : m.regs 1=head xs) :
    ∃ n, Run 0 4 m n (5*xs.length+9) ∧ Preserves m.heap n.heap 7 ∧ n.regs 0=head xs.reverse ∧
      n.regs 1=.nil ∧ n.regs 2=.nil ∧ n.regs 3=.nil ∧ Chain n.heap 7 xs.reverse := by
  obtain ⟨n,go,frame,ret,z,e,l,chain,_⟩ := run_framed xs m chain top
  exact ⟨n,go,frame,ret,z,e,l,chain⟩

end ReverseMachine
end DCH.Merger.Physical
