module
public import DCH.Unified.Merger.DisjointCore.OriginArchive
public import DCH.Unified.Merger.DisjointCore.FillOwners
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

variable {v : Loc} {u : IncidentRec}

theorem replace (a : Placement h g x.all.toFinset tab) (graph : Graph x root h)
    (m : v ∈ x.all) (eq : u.addr = (tab v).addr) :
    Placement h (g.insert u.addr (incidentRow u)) x.all.toFinset (extend tab v u) := by
  have n := List.mem_toFinset.mpr m
  have addr (w) : (extend tab v u w).addr = (tab w).addr := by
    by_cases e : w = v
    · subst w;rw [extend,Function.update_self,eq]
    rw [extend,Function.update_of_ne e]
  have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (a.rows v n))
  have off {i} (k : i ∈ h) : i ≠ u.addr := fun e => a.fresh _ n (e.trans eq ▸ k)
  constructor
  · rw [keys_insert_eq,eq,Finset.insert_eq_of_mem live,a.keys]
    simp only [incidentIds,addr]
  · simp only [addr];exact a.fresh
  · simp only [addr];exact a.inj
  · intro w k
    by_cases e : w = v
    · subst w;rw [extend,Function.update_self];exact Finmap.lookup_insert _
    rw [extend,Function.update_of_ne e,Finmap.lookup_insert_of_ne _
      (show (tab w).addr ≠ u.addr from fun d => e (a.inj w k v n (d.trans eq))),a.rows _ k]
  · intro w k r rd
    rw [Finmap.lookup_insert_of_ne _ (off (Finmap.mem_of_lookup_eq_some rd)),a.loc _ k _ rd,
      pinned,pinned,addr]
  · intro w k
    rw [Finmap.lookup_insert_of_ne _ (off (Finmap.mem_of_lookup_eq_some
      (graph.baseRows (List.mem_toFinset.mp k)).1)),a.cache _ k]
  intro i k d
  rw [Finmap.lookup_insert_of_ne _ (off k),a.keep i k d]

end DCH.Unified.Merger.DisjointCore.Placement
