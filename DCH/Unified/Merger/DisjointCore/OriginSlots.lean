module
public import DCH.Unified.Merger.DisjointCore.IncidentLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

def IncidentRec.setOrigin (u : IncidentRec) (high : Bool) (w : Option ℕ) : IncidentRec :=
  if high then {u with originLeftSite := w} else {u with originRightSite := w}

def writeOrigin (high : Bool) : Micro :=
  .seq (.read 0 6 2) (.write 2 (if high then 4 else 5) 1)

variable {s : Mem} {v : Loc} {u : IncidentRec} {w : Option ℕ}

theorem writeOrigin_runs (high : Bool) (cur : s.reg 0 = .ptr v.addr) (site : s.reg 1 = optPtr w)
    (path : IndexedLoc s.heap v u) (apart : v.addr ≠ u.addr) :
    ∃ t, ((writeOrigin high).toRoutine 8).Runs s t 3 s.size ∧
      t.heap = s.heap.insert u.addr (incidentRow (u.setOrigin high w)) ∧
      IndexedLoc t.heap v (u.setOrigin high w) ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  obtain ⟨r,lk,ptr,cut⟩ := path.loc
  let t : Mem := ⟨(s.put 2 (.ptr u.addr)).reg,s.heap.insert u.addr (incidentRow (u.setOrigin high w))⟩
  have eq : Function.update (incidentRow u) (if high then 4 else 5) (optPtr w) =
      incidentRow (u.setOrigin high w) := by
    funext j;cases high <;> fin_cases j <;> rfl
  have ev : (writeOrigin high).exec s = some t := by
    simp +decide [writeOrigin,Step.exec,t,cur,lk,ptr,Store.put,site,path.record,eq]
  have addr : (u.setOrigin high w).addr = u.addr := by cases high <;> rfl
  exact ⟨t,(Step.sound _ _ ev).1,rfl,⟨⟨_,(Finmap.lookup_insert_of_ne _ apart).trans lk,
    by rw [addr];exact ptr,cut⟩,by rw [addr];exact Finmap.lookup_insert _⟩,rfl,rfl⟩

namespace IncidentLane

variable {h g : Heap} {p : Word} {xs : List (Loc × IncidentRec)}

theorem Book.domain (a : Book h g p xs) :
    g.keys = h.keys ∪ (xs.map (fun z => z.2.addr)).toFinset := by
  induction a with
  | nil => simp
  | cons _ lk _ _ ih =>
    rw [install,keys_insert_eq,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)),ih]
    simp [Finset.union_insert]

theorem Book.distinct (a : Book h g p xs) :
    (xs.map (fun z => z.2.addr)).Nodup ∧ ∀ z ∈ xs, z.2.addr ∉ h := by
  induction a with
  | nil => simp
  | @cons g v r u xs prev lk empty fresh ih =>
    rw [← Finmap.mem_keys,prev.domain,Finset.mem_union,not_or] at fresh
    refine ⟨List.nodup_cons.mpr ⟨fun m => fresh.2 (List.mem_toFinset.mpr m),ih.1⟩,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl | tail
    · exact fun e => fresh.1 (Finmap.mem_keys.mpr e)
    exact ih.2 _ tail

end IncidentLane
end DCH.Unified.Merger.DisjointCore
