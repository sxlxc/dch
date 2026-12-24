module
public import DCH.Unified.Merger.SpineFront.OwnerBody
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath RetireQueue

def freeSite (j : Port) : Routine 124 10 :=
  .seq 0 (rCopy j 0) (destroy.code.bank 90)
def oneCost := 2 + destroy.rate * 8

def saved (s t : State) := ∀ i : Port, 34 ≤ i.val → t.reg i = s.reg i

structure Erased (h k : Heap) (del : ℕ → Prop) : Prop where
  removed : ∀ i, del i → i ∈ h ∧ i ∉ k
  other : ∀ i, ¬del i → k.lookup i = h.lookup i

variable {z : SiteData} {h k f : Heap} {j : Port} {s : State}

theorem freeSite_runs (sp : Split s.heap h f) (rd : Ready z h)
    (nd : z.ids.Nodup) (arg : s.reg j = .ptr z.addr) :
    ∃ t k, (freeSite j).Runs s t oneCost s.size ∧ Split t.heap k f ∧
      Erased h k (· ∈ z.ids) ∧ saved s t ∧ t.size + z.ids.length = s.size := by
  obtain ⟨sz,a,frag,own⟩ := rd
  obtain ⟨k,part,away⟩ := DisjointCoreFront.separate frag.read
  have sep := sp.sep
  rw [part.eq] at sep
  have both := rows_disjoint_union_left.mp sep
  have split : Split s.heap a (k ∪ f) :=
    ⟨by rw [sp.eq,part.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨part.sep,both.1⟩⟩
  let u := s.put 0 (s.reg j)
  have pos : (u.base (R:=34) (K:=90)).reg 0 = .ptr z.addr := arg
  obtain ⟨v,ev,out⟩ := destroy.sound (u.base (R:=34) (K:=90)) (pos.symm ▸ own) split.eq split.sep
  have run := destroy.code.bank_runs (u.extra (R:=34) (K:=90)) ev
  rw [Store.extend_base] at run
  let t := v.extend (u.extra (R:=34) (K:=90))
  have eq : t.heap = k ∪ f := out
  have keys : a.keys = z.ids.toFinset := by ext i;rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]
  have bound : 1+a.keys.card ≤ 8 := by rw [keys];have := List.toFinset_card_le z.ids;omega
  refine ⟨t,k,(Routine.seq_runs 0 (rCopy_runs s j 0) run).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _) (max_le le_rfl le_rfl),
    ⟨eq,both.2⟩,⟨?_,?_⟩,?_,?_⟩
  · intro i m
    have hit := (frag.mem _).mpr m
    rw [part.eq]
    exact ⟨Finmap.mem_union.mpr (.inl hit),part.sep i hit⟩
  · exact fun i m => away i (by rw [Finmap.mem_keys,frag.mem];exact m)
  · intro i hi
    let q : Fin 90 := ⟨i.val-34,by omega⟩
    have e : Fin.natAdd 34 q = i := Fin.ext (Nat.add_sub_of_le hi)
    have nz : i ≠ 0 := by intro zero;rw [zero] at hi;contradiction
    rw [←e]
    simp only [t,Store.extend,Fin.addCases_right,Store.extra]
    rw [e];exact Function.update_of_ne nz ..
  rw [Store.size,Store.size,eq,split.size,keys,Nat.add_comm]
  exact congrArg (· + (k ∪ f).keys.card) (List.toFinset_card_of_nodup (by assumption)).symm

end Crossing

end DCH.Unified.Merger.SpineFront
