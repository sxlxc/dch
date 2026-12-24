module
public import DCH.Unified.Merger.TieBookWrapper.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

theorem reclaim_runs {M : DisjointPaddedMerger} {d : Directory} {dir k : ℕ} {I : Inputs}
    {loc : LocatorTable} {s : State M} {h f : Heap} (rep : Rep M d dir I loc k h)
    (x : Split s.heap h f) (top : (view s).reg 9 = .ptr dir) :
    ∃ t work, (reclaim M).Runs s t work s.size ∧ t.heap = f ∧ work ≤ rate M*(1+h.keys.card) := by
  obtain ⟨r,H,u,c,b,w,_,core,bk,cb,n,rfl⟩ := rep.parts
  have nf : dir ∉ f := x.sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have sep : (c ∪ b).Disjoint f := fun _ m => x.sep _ (Finmap.mem_insert.mpr (.inr m))
  obtain ⟨cf,bf⟩ := rows_disjoint_union_left.mp sep
  have fresh : dir ∉ b ∪ (c ∪ f) := by
    simp only [Finmap.mem_union,not_or] at n ⊢
    exact ⟨n.2,n.1,nf⟩
  have eq : (view s).heap = (b ∪ (c ∪ f)).insert dir (header r w) := by
    change s.heap = _
    rw [x.eq,← Finmap.insert_union,rows_union_comm cb,Finmap.union_assoc]
  obtain ⟨y,go,heap,ptr⟩ := freeBook_runs bk fresh eq
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm cb,bf⟩) top
  obtain ⟨z,one,e⟩ := embed_runs go
  rw [← e] at heap ptr
  obtain ⟨j,k',run,hj,fee⟩ := M.reclaimCore_runs (body z) f core heap cf ptr
  obtain ⟨t,two,ht,_⟩ := call_runs run
  have sz : (body z).size ≤ s.size := one.output_size
  refine ⟨t,_,(Routine.seq_runs (bank M 8) one two).mono le_rfl (max_le le_rfl sz),ht.trans hj,?_⟩
  rw [keys_insert_card_of_notMem _ n,rows_union_card cb,rate,Nat.add_mul,Nat.mul_assoc]
  have le := Nat.mul_le_mul_left M.C (show 1+c.keys.card ≤ 1+(c.keys.card+b.keys.card+1) by omega)
  omega

end DCH.Unified.Merger.TieBookWrapper
