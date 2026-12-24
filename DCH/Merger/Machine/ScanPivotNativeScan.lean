module

public import DCH.Merger.Machine.ScanPivotNativeClone
import Mathlib.Tactic

/-! Charge one copied occurrence per forward step. The slot reserved for any coincident point starts blank in every copy, and the allocator never writes to the borrowed packet. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}

structure Copy (h k : Storage) (xs ys : List Cell) : Prop where
  fresh : Allocated h k (ys.map Cell.addr).reverse
  chain : Chain k 1 ys
  points : ys.map Cell.point=xs.map Cell.point
  bases : ys.map Cell.base=xs.map Cell.base
  blank : ∀y∈ys,FingerTree.Code.read k y.addr 5=some .nil

theorem Copy.extends_ (copy : Copy h k xs ys) : Extends h k := fun _ _ e => copy.fresh.lookup e

theorem Copy.count (copy : Copy h k xs ys) : ys.length=xs.length := by
  simpa using congrArg List.length copy.points

theorem Copy.room (copy : Copy h k xs ys) : k.keys.card=h.keys.card+xs.length := by
  simpa [copy.count] using copy.fresh.size

theorem scan (xs : List Cell) (h : Storage) (m : Memory) (c : Cell) (i : ℕ)
    (chain : Chain h 1 xs) (base : Base h c) (free : i∉h.keys)
    (present : m.heap=h.insert i (row c.base))
    (cur : m.regs 1=head xs) (blank : m.regs 3=.nil) (prev : m.regs 4=.ptr i) :
    ∃n ys,Trace (machine blocks) (At 2 m) (At 4 n) (8*xs.length+1) (m.heap.keys.card+xs.length) ∧
      Copy h n.heap (c::xs) (replica i c::ys) ∧ n.regs 0=m.regs 0 ∧
      n.regs 2=m.regs 2 ∧ n.regs 9=m.regs 9 := by
  induction xs generalizing m h c i with
  | nil =>
    have go := block blocks (b:=2) (dst:=4) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,cur,head,blank])
    refine ⟨m,[],by simpa [blocks] using go,?_,rfl,rfl,rfl⟩
    rw [present]
    have stored : Base (h.insert i (row c.base)) (replica i c) :=
      extended_base (Extends.insert _ _ _ free) base
    exact ⟨Allocated.nil.push _ _ free,⟨_,Finmap.lookup_insert ..,rfl,rfl,stored,trivial⟩,
      rfl,rfl,by simp [replica,FingerTree.Code.read,row]⟩
  | cons x xs ih =>
    let mid := h.insert i (linked c.base m.fresh)
    let z := advance m x xs (mid.insert m.fresh (row x.base))
    have free' : m.fresh∉mid.keys := by
      have keys : mid.keys=m.heap.keys := by rw [present]; simp [mid,insertKeys]
      rw [keys]
      exact m.fresh_absent
    have ext : Extends h mid := Extends.insert _ _ _ free
    obtain ⟨n,ys,run,copy,a,b,f⟩ := ih mid z x m.fresh (ext.chain chain.tail)
      (extended_base ext (SourceSplice.Chain.hasPayload chain List.mem_cons_self).2)
      free' rfl (by simp [z,advance,Function.update]) (by simp [z,advance,Function.update,blank]) rfl
    have go := block blocks (b:=2) (dst:=3) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,cur,head,blank])
    have step : Trace (machine blocks) (At 2 m) (At 2 z) 8 (m.heap.keys.card+1) := by
      simpa [blocks] using go.then_ (advance_exec chain free present cur prev)
    have sz : z.heap.keys.card=m.heap.keys.card+1 := by
      have keys : mid.keys=m.heap.keys := by rw [present]; simp [mid,insertKeys]
      simp [z,advance,insertKeys,Finset.card_insert_of_notMem m.fresh_absent,keys]
    have old : n.heap.lookup i=some (linked c.base m.fresh) :=
      copy.extends_ _ _ (Finmap.lookup_insert ..)
    have stored : Base n.heap (replica i c) := extended_base (ext.trans copy.extends_) base
    refine ⟨n,replica m.fresh x::ys,(step.then_ run).weaken (by simp;omega) (by rw [sz];simp;omega),?_,
      a.trans rfl,b.trans rfl,f.trans rfl⟩
    refine ⟨?_,⟨_,old,rfl,rfl,stored,copy.chain⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.reverse_cons]
      exact append_allocated (Allocated.nil.push _ _ free) copy.fresh
    · exact congrArg (List.cons c.point) copy.points
    · exact congrArg (List.cons c.base) copy.bases
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|later
      · simp [replica,FingerTree.Code.read,old,linked,row]
      exact copy.blank _ later

end DCH.JoinDelete.Physical.ForkPath.Borrowed
