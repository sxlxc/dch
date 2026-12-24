module
public import DCH.Unified.Merger.DisjointCore.Rows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

structure IncidentRec where
  addr : ℕ
  contactLeft : Option ℕ
  contactRight : Option ℕ
  sourceLeft : Option ℕ
  sourceRight : Option ℕ
  originLeftSite : Option ℕ
  originRightSite : Option ℕ
  hitSites : HitSites

def incidentRow (u : IncidentRec) : Row :=
  ![optPtr u.contactLeft,optPtr u.contactRight,optPtr u.sourceLeft,optPtr u.sourceRight,
    optPtr u.originLeftSite,optPtr u.originRightSite,optPtr (u.hitSites 0),
    optPtr (u.hitSites 1),optPtr (u.hitSites 2),optPtr (u.hitSites 3)]

structure IndexedLoc (h : Heap) (v : Loc) (u : IncidentRec) : Prop where
  loc : ∃ row, h.lookup v.addr = some row ∧ row 6 = .ptr u.addr ∧ row 7 = optPtr v.shortcut
  record : h.lookup u.addr = some (incidentRow u)

def IncidentRec.blank (i : ℕ) : IncidentRec :=
  ⟨i,none,none,none,none,none,none,noHits⟩

theorem incident_blank (i : ℕ) : incidentRow (.blank i) = fun _ => .nil := by
  funext j;fin_cases j <;> rfl

def allocIncident : Micro := .seq (.alloc 6) (.write 0 6 6)
def releaseIncident : Micro := .seqList [.read 0 6 6,.clear 7,.write 0 6 7,.free 6]

theorem allocIncident_runs {s : Mem} {v : Loc} {r : Row} (cur : s.reg 0 = .ptr v.addr)
    (lk : s.heap.lookup v.addr = some r) (cut : r 7 = optPtr v.shortcut) :
    ∃ t i, (allocIncident.toRoutine 8).Runs s t 3 (s.size+1) ∧ i ∉ s.heap ∧
      IndexedLoc t.heap v (.blank i) ∧ t.reg 0 = s.reg 0 ∧ t.reg 8 = s.reg 8 ∧
      t.heap = (s.heap.insert v.addr (Function.update r 6 (.ptr i))).insert i
        (incidentRow (.blank i)) := by
  let i := s.heap.keys.sup Nat.succ
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have ne : v.addr ≠ i := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some lk)
  let g := s.heap.insert v.addr (Function.update r 6 (.ptr i))
  let t : Mem := ⟨(s.put 6 (.ptr i)).reg,g.insert i (incidentRow (.blank i))⟩
  have ev : allocIncident.exec s = some t := by
    simp +decide [allocIncident,Step.exec,Store.put,cur,lk,show s.heap.keys.sup Nat.succ = i from rfl,
      Finmap.lookup_insert_of_ne _ ne,t,g,incident_blank]
    rw [Finmap.insert_insert_of_ne _ ne]
  refine ⟨t,i,(Step.sound _ _ ev).1,fr,⟨⟨Function.update r 6 (.ptr i),?_,?_,?_⟩,Finmap.lookup_insert _⟩,rfl,rfl,rfl⟩
  · exact (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)
  · rfl
  exact cut

theorem releaseIncident_runs {s : Mem} {v : Loc} {u : IncidentRec} {r : Row}
    (cur : s.reg 0 = .ptr v.addr) (lk : s.heap.lookup v.addr = some r)
    (ptr : r 6 = .ptr u.addr) (live : s.heap.lookup u.addr = some (incidentRow u))
    (ne : u.addr ≠ v.addr) :
    ∃ t, (releaseIncident.toRoutine 8).Runs s t 7 s.size ∧
      t.heap = (s.heap.erase u.addr).insert v.addr (Function.update r 6 .nil) ∧
      u.addr ∉ t.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 8 = s.reg 8 := by
  let g := s.heap.insert v.addr (Function.update r 6 .nil)
  let t : Mem := ⟨((s.put 6 (.ptr u.addr)).put 7 .nil).reg,g.erase u.addr⟩
  have mem : u.addr ∈ g := Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some live))
  have ev : releaseIncident.exec s = some t := by
    simp +decide [releaseIncident,Step.seqList,Step.exec,Store.put,cur,lk,ptr,t,mem,g]
  refine ⟨t,(Step.sound _ _ ev).1,?_,by simp [t],rfl,rfl⟩
  apply Finmap.ext_lookup
  intro i
  by_cases e : i = u.addr
  · subst i;simp [t,ne]
  rw [show t.heap = g.erase u.addr from rfl,Finmap.lookup_erase_ne e]
  by_cases a : i = v.addr
  · subst i;simp [g]
  simp [g,Finmap.lookup_insert_of_ne _ a,Finmap.lookup_erase_ne e]

end DCH.Unified.Merger.DisjointCore
