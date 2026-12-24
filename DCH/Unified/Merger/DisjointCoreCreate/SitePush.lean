module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteBlock
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split emptySep)
namespace Archive

variable {f g h k : Heap} {z : SiteData} {a b : EndSpec} {r : ℝ}
  {n : Option ℕ} {i : ℕ} {w : Word}

theorem head_mem (head : SiteHead f (optPtr n)) : ∀ i, n = some i → i ∈ f := by
  intro i e
  subst n
  change SiteHead f (.ptr i) at head
  cases head with
  | cons lk => exact Finmap.mem_of_lookup_eq_some lk

theorem exchange (sp : Split h g f) (head : SiteHead f (optPtr n)) (fr : z.addr ∉ h) :
    Split ((updField h n 0 (.ptr z.addr)).insert z.addr (siteRow z .nil (optPtr n))) g
      ((updField f n 0 (.ptr z.addr)).insert z.addr (siteRow z .nil (optPtr n))) := by
  have p : Split h f g := ⟨sp.eq.trans (rows_union_comm sp.sep),rows_disjoint_comm sp.sep⟩
  have q := (p.poke (head_mem head) 0 (.ptr z.addr)).insert (p.fresh fr).2
    (siteRow z .nil (optPtr n))
  exact ⟨q.eq.trans (rows_union_comm q.sep),rows_disjoint_comm q.sep⟩

theorem Inserted.push (a₀ : Inserted f h n z a b r) (head : SiteHead f (optPtr n)) :
    Push f h n z := by
  obtain ⟨k,layer,fresh,rfl⟩ := a₀.rows
  obtain ⟨_,part,block⟩ := Layers.block layer a₀.keys a₀.vacant
  exact ⟨_,block,(part.fresh fresh).2,exchange part head fresh⟩

theorem Push.isolated (a₀ : Push f h none z) :
    ∃ k, Split h k f ∧ sites.owns (.ptr z.addr) k ∧ Inventory k z.ids := by
  obtain ⟨g,block,fr,p⟩ := a₀.parts
  let row := siteRow z .nil .nil
  let one := single z.addr row
  have e : f.insert z.addr row = one ∪ f := by
    unfold one single;rw [← Finmap.insert_union,Finmap.empty_union]
  change Split h g (f.insert z.addr row) at p
  rw [e] at p
  obtain ⟨d,e⟩ := rows_disjoint_union_right.mp p.sep
  have own : sites.owns (.ptr z.addr) (g ∪ one) :=
    Chain.cons (r:=row) (b:=∅) (block.own _ _) Chain.nil Finmap.notMem_empty d
  have sep := rows_disjoint_union_left.mpr ⟨e,single_disjoint (r:=row) fr⟩
  refine ⟨_,⟨by rw [p.eq,Finmap.union_assoc],sep⟩,own,?_,?_⟩
  · rw [Finmap.keys_union,block.inv.keys]
    simp [single,keys_insert_eq,SiteData.ids]
    ext i;simp only [Finset.mem_insert];tauto
  rw [rows_union_card d,block.inv.count]
  simp [one,single,keys_insert_eq,SiteData.ids]

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
