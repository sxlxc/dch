module
public import DCH.Unified.Merger.DisjointCore.BuildBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Micro)
open FingerTree24Mut (Step)

def prependSite : Micro := .seqList [.alloc 5,.write 5 1 0,.write 5 2 1,.write 5 3 2,
  .write 5 4 3,.write 5 6 4,.clear 6,.ifEq 0 6 .skip (.write 0 0 5),.copy 5 0]

def SiteData.freshAt (z : SiteData) (i : ℕ) := {z with addr := i,owner := none}

inductive SiteHead (h : Heap) : Word → Prop
  | nil : SiteHead h .nil
  | cons {j : ℕ} {z : SiteData} {w : Word} (lk : h.lookup j = some (siteRow z .nil w)) :
    SiteHead h (.ptr j)

/-- Only the old head's back link can change when a new site is added. -/
theorem prependSite_runs {s : Mem} (z : SiteData) (head : SiteHead s.heap (s.reg 0))
    (left : s.reg 1 = .ptr z.lo.addr) (right : s.reg 2 = .ptr z.hi.addr)
    (handle : s.reg 3 = z.handle) (flags : s.reg 4 = z.flags) :
    ∃ t i, (prependSite.toRoutine 9).Runs s t 18 (s.size+1) ∧ i ∉ s.heap ∧
      t.reg 0 = .ptr i ∧ t.heap.lookup i = some (siteRow (z.freshAt i) .nil (s.reg 0)) ∧
      t.heap.keys = insert i s.heap.keys ∧
      (∀ j, j ≠ i → s.reg 0 ≠ .ptr j → t.heap.lookup j = s.heap.lookup j) ∧
      (∀ j row, s.reg 0 = .ptr j → s.heap.lookup j = some row →
        t.heap.lookup j = some (Function.update row 0 (.ptr i))) := by
  let i := s.heap.keys.sup Nat.succ
  let r := siteRow (z.freshAt i) .nil (s.reg 0)
  let u := ((s.put 5 (.ptr i)).put 6 .nil).put 0 (.ptr i)
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have row : Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 10 => Word.nil) 1 (s.reg 0)) 2 (.ptr z.lo.addr))
      3 (.ptr z.hi.addr)) 4 z.handle) 6 z.flags = r := by
    funext f;fin_cases f <;> rfl
  generalize cur : s.reg 0 = w at head
  cases head with
  | nil =>
    let t : Mem := ⟨u.reg,s.heap.insert i r⟩
    have ev : prependSite.exec s = some t := by
      simp [cur] at row
      simp +decide [prependSite,Step.seqList,Step.exec,Store.put,t,u,cur,left,right,handle,flags,row,i]
    refine ⟨t,i,(Step.sound _ _ ev).1,fr,by simp [t,u,Store.put],by simp [t,r,cur],
      keys_insert_eq _ _ _,fun _ he _ => Finmap.lookup_insert_of_ne _ he,?_⟩
    simp
  | @cons j old w lk =>
    let a := siteRow old .nil w
    have mem := Finmap.mem_of_lookup_eq_some lk
    have ne : j ≠ i := fun e => fr (e ▸ mem)
    let t : Mem := ⟨u.reg,(s.heap.insert i r).insert j (Function.update a 0 (.ptr i))⟩
    have ev : prependSite.exec s = some t := by
      rw [cur] at row
      simp +decide [prependSite,Step.seqList,Step.exec,Store.put,t,u,cur,left,right,handle,flags,row,
        show s.heap.keys.sup Nat.succ = i from rfl,Finmap.lookup_insert_of_ne _ ne,lk,a]
    rw [← cur]
    refine ⟨t,i,(Step.sound _ _ ev).1,fr,by simp [t,u,Store.put],
      (Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _),?_,?_,?_⟩
    · change ((s.heap.insert i r).insert j _).keys = _
      rw [keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem
        (Finset.mem_insert_of_mem (Finmap.mem_keys.mpr mem))]
    · intro k diff away
      have kj : k ≠ j := fun e => away (e.symm ▸ cur)
      exact (Finmap.lookup_insert_of_ne _ kj).trans (Finmap.lookup_insert_of_ne _ diff)
    intro k q eq rd
    obtain rfl := Word.ptr.inj (cur.symm.trans eq)
    obtain rfl := Option.some.inj (lk.symm.trans rd)
    exact Finmap.lookup_insert _

end DCH.Unified.Merger.DisjointCore
