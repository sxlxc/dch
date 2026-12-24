module
public import DCH.Unified.Merger.DisjointCoreFront.Rays
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open FingerTree24Mut (Step)
open TieBookWrapper (Mem Micro)

def enqueue (b : Bool) : Micro := .seqList [
  .read 0 (if b then 3 else 2) 5,.write 5 3 4,.write 0 7 1,.write 0 8 2,
  .write 0 9 3,.copy 0 3]

def enqueueSite (b : Bool) : Routine R_front 10 :=
  ((enqueue b).toRoutine 8 |>.bank 19).bank spare

def boundary (z : SiteData) (b : Bool) := if b then z.hi else z.lo

variable {z : SiteData} {b : Bool} {p q : Word}

/-- Publish one segment and its stop in the dedicated boundary record.
Register 3 holds the old worklist on entry and the new head on exit. -/
theorem enqueueSite_runs {s : Store R_front 10}
    (cur : (small s).reg 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q))
    (bound : s.heap.lookup (boundary z b).addr = some (boundRow (boundary z b)))
    (ne : z.addr ≠ (boundary z b).addr) :
    let u := small s
    let end_ := boundary z b
    let next := siteRow z p q (u.reg 1) (u.reg 2) (u.reg 3)
    ∃ t, (enqueueSite b).Runs s t 11 s.size ∧ (small t).reg 3 = .ptr z.addr ∧
      t.heap.keys = s.heap.keys ∧ t.heap.lookup z.addr = some next ∧
      t.heap.lookup end_.addr = some (boundRow end_ (u.reg 4)) ∧
      next 5 = optPtr (z.owner.map OwnerRec.addr) ∧
      ∀ i, i ≠ z.addr → i ≠ end_.addr → t.heap.lookup i = s.heap.lookup i := by
  intro u end_ next
  let stop := boundRow end_ (u.reg 4)
  let v : Mem := ⟨((u.put 5 (.ptr end_.addr)).put 3 (.ptr z.addr)).reg,
    (s.heap.insert end_.addr stop).insert z.addr next⟩
  have edge : (siteRow z p q) (if b then 3 else 2) = .ptr end_.addr := by cases b <;> rfl
  have endRow : Function.update (boundRow end_) 3 (u.reg 4) = stop := by
    funext i;fin_cases i <;> rfl
  have changed : Function.update (Function.update (Function.update
      (siteRow z p q) 7 (u.reg 1)) 8 (u.reg 2)) 9 (u.reg 3) = next := by
    funext i;fin_cases i <;> rfl
  change u.reg 0 = _ at cur
  change u.heap.lookup z.addr = _ at site
  change u.heap.lookup end_.addr = some (boundRow end_) at bound
  change z.addr ≠ end_.addr at ne
  have ev : (enqueue b).exec u = some v := by
    simp +decide [enqueue,Step.seqList,Step.exec,cur,site,edge,bound,endRow,
      Finmap.lookup_insert_of_ne _ ne,changed,Store.put,v]
    rfl
  have go : ((enqueue b).toRoutine 8).Runs u v 11 u.size := (Step.sound _ _ ev).1
  let e := (wide s).extra (R:=16) (K:=19)
  let ext := s.extra (R:=35) (K:=spare)
  have one := ((enqueue b).toRoutine 8).bank_runs e go
  have eq : u.extend e = wide s := Store.extend_base _
  rw [eq] at one
  have two := (((enqueue b).toRoutine 8).bank 19).bank_runs ext one
  have top : (wide s).extend ext = s := Store.extend_base _
  rw [top] at two
  refine ⟨_,two,?_,?_,Finmap.lookup_insert _,
    (Finmap.lookup_insert_of_ne _ ne.symm).trans (Finmap.lookup_insert _),rfl,?_⟩
  · have back : small ((v.extend e).extend ext) = v := by simp [small]
    rw [back];rfl
  · change ((u.heap.insert end_.addr stop).insert z.addr next).keys = u.heap.keys
    rw [keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some bound)),Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
      (Finmap.mem_of_lookup_eq_some site))]
  intro i a c
  exact (Finmap.lookup_insert_of_ne _ a).trans (Finmap.lookup_insert_of_ne _ c)

end DCH.Unified.Merger.DisjointCoreFront
