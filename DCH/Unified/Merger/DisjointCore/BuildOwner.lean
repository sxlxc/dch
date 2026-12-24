module
public import DCH.Unified.Merger.DisjointCore.BuildSite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Micro Split)
open FingerTree24Mut (Step)

def addOwner : Micro := .seqList [.alloc 5,.const 0 6,.write 5 0 1,.write 5 1 2,
  .write 5 2 3,.write 5 3 4,.write 5 4 6,.write 5 5 0,.write 0 5 5]

def SiteData.assign (z : SiteData) (o : OwnerRec) := {z with owner := some o}

private theorem assign_eq (z : SiteData) (o : OwnerRec) (p q : Word) :
    Function.update (siteRow z p q) 5 (.ptr o.addr) = siteRow (z.assign o) p q := by
  funext i
  fin_cases i <;> rfl

/-- Save both contacts and both canonical sources, then link the owner
and site in both directions. Only a vacant owner slot may be filled. -/
theorem addOwner_runs {s : Mem} {z : SiteData} {p q : Word}
    (site : s.reg 0 = .ptr z.addr) (read : s.heap.lookup z.addr = some (siteRow z p q))
    (vacant : z.owner = none) (a b c d : Loc)
    (l : s.reg 1 = .ptr a.node) (r : s.reg 2 = .ptr b.node)
    (ls : s.reg 3 = .ptr c.node) (rs : s.reg 4 = .ptr d.node) :
    ∃ (t : Mem) (j : ℕ), let o : OwnerRec := ⟨j,a,b,c,d⟩
      (addOwner.toRoutine 9).Runs s t 17 (s.size+1) ∧
      j ∉ s.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 5 = .ptr j ∧
      Split t.heap (single j (ownerRow o z.addr))
        (s.heap.insert z.addr (siteRow (z.assign o) p q)) ∧
      leaf.owns (t.reg 5) (single j (ownerRow o z.addr)) ∧
      t.heap.lookup z.addr = some (siteRow (z.assign o) p q) ∧
      (siteRow z p q) 5 = .nil := by
  let j := s.heap.keys.sup Nat.succ
  let o : OwnerRec := ⟨j,a,b,c,d⟩
  let w := ownerRow o z.addr
  let h := s.heap.insert z.addr (siteRow (z.assign o) p q)
  let t : Mem := ⟨((s.put 5 (.ptr j)).put 6 (.scalar 0)).reg,h.insert j w⟩
  have fr : j ∉ s.heap := fresh_notMem_heap _
  have ne : z.addr ≠ j := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some read)
  have ev : addOwner.exec s = some t := by
    have eq : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr a.node))
        1 (.ptr b.node)) 2 (.ptr c.node)) 3 (.ptr d.node)) 4 (.scalar 0)) 5 (.ptr z.addr) = w := by
      funext i;fin_cases i <;> rfl
    simp +decide [addOwner,Step.seqList,Step.exec,Store.put,site,read,l,r,ls,rs,t,h,eq,
      show s.heap.keys.sup Nat.succ = j from rfl,Finmap.lookup_insert_of_ne _ ne]
    rw [Finmap.insert_insert_of_ne _ ne.symm,show j = o.addr from rfl,assign_eq]
  have ptr : t.reg 5 = .ptr j := by simp +decide [t,Store.put]
  refine ⟨t,j,(Step.sound _ _ ev).1,fr,by simp +decide [t,Store.put],ptr,⟨?_,?_⟩,?_,
    (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _),?_⟩
  · unfold single;rw [← Finmap.insert_union,Finmap.empty_union]
  · exact single_disjoint (fun m => (Finmap.mem_insert.mp m).elim ne.symm fr)
  · rw [ptr];exact leaf_owns _ rfl
  change optPtr (z.owner.map OwnerRec.addr) = _
  rw [vacant];rfl

end DCH.Unified.Merger.DisjointCore
