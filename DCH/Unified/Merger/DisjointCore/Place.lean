module
public import DCH.Unified.Merger.DisjointCore.Placement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {root i : ℕ} {h g : Heap} {vs : Finset Loc} {tab : IncidentTable}
  {v : Loc} {r : Row}

def mount (g : Heap) (v : Loc) (r : Row) (u : IncidentRec) :=
  ((g.insert v.cache (cached v)).insert v.addr (pinned r u)).insert u.addr (incidentRow u)

def extend (tab : IncidentTable) (v : Loc) (u : IncidentRec) := Function.update tab v u

theorem away (graph : Graph x root h) (sub : ∀ w ∈ vs, w ∈ x.all)
    (m : v ∈ x.all) (out : v ∉ vs) :
    ∀ w ∈ vs, (v.addr ≠ w.addr ∧ v.addr ≠ w.cache) ∧
      (v.cache ≠ w.addr ∧ v.cache ≠ w.cache) := by
  intro w n
  have d := graph.separate m (sub w n)
  obtain ⟨p,q⟩ := d.2 (fun e => out (e.symm ▸ n))
  exact ⟨⟨p,d.1⟩,(graph.separate (sub w n) m).1.symm,q⟩

theorem add (a : Placement h g vs tab) (graph : Graph x root h) (sub : ∀ w ∈ vs, w ∈ x.all)
    (m : v ∈ x.all) (out : v ∉ vs) (lk : h.lookup v.addr = some r)
    {u : IncidentRec} (fr : u.addr ∉ g) :
    Placement h (mount g v r u) (insert v vs) (extend tab v u) := by
  have loc := Finmap.mem_of_lookup_eq_some lk
  have ca := Finmap.mem_of_lookup_eq_some (graph.baseRows m).1
  have keep {k} (mk : k ∈ g) (b : k ≠ v.addr) (c : k ≠ v.cache) :
      (mount g v r u).lookup k = g.lookup k := by
    rw [mount,Finmap.lookup_insert_of_ne _ (show k ≠ u.addr from fun e => fr (e ▸ mk)),
      Finmap.lookup_insert_of_ne _ b,Finmap.lookup_insert_of_ne _ c]
  have oldTab (w) (n : w ∈ vs) : extend tab v u w = tab w :=
    Function.update_of_ne (show w ≠ v from fun e => out (e ▸ n)) ..
  have diff (w) (n : w ∈ vs) : (tab w).addr ≠ u.addr :=
    fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some (a.rows w n))
  have ids : incidentIds (insert v vs) (extend tab v u) = insert u.addr (incidentIds vs tab) := by
    rw [incidentIds,Finset.image_insert,show extend tab v u v = u from Function.update_self ..]
    exact congrArg (insert u.addr) (Finset.image_congr (fun w n => congrArg _ (oldTab w n)))
  have eql : extend tab v u v = u := Function.update_self ..
  constructor
  · rw [mount,keys_insert_eq,keys_insert_eq,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (a.old ca)),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (a.old loc)),a.keys,ids,Finset.union_insert]
  · intro w n
    rcases Finset.mem_insert.mp n with rfl|k
    · rw [eql]; exact fun e => fr (a.old e)
    rw [oldTab w k];exact a.fresh _ k
  · intro w n z q
    rcases Finset.mem_insert.mp n with rfl|k <;> rcases Finset.mem_insert.mp q with rfl|l
    · exact fun _ => rfl
    · rw [eql,oldTab z l];exact fun e => (diff _ l e.symm).elim
    · rw [eql,oldTab w k];exact fun e => (diff _ k e).elim
    rw [oldTab w k,oldTab z l];exact a.inj _ k _ l
  · intro w n
    rcases Finset.mem_insert.mp n with rfl|k
    · rw [eql];exact Finmap.lookup_insert _
    rw [oldTab w k,keep (Finmap.mem_of_lookup_eq_some (a.rows _ k))
      (fun e => a.fresh _ k (e.symm ▸ loc)) (fun e => a.fresh _ k (e.symm ▸ ca)),a.rows _ k]
  · intro w n t rd
    rcases Finset.mem_insert.mp n with rfl|k
    · obtain rfl := Option.some.inj (lk.symm.trans rd)
      rw [eql,mount,Finmap.lookup_insert_of_ne _
        (show w.addr ≠ u.addr from fun e => fr (e ▸ a.old loc)),Finmap.lookup_insert]
    have z := away graph sub m out w k
    rw [oldTab w k,keep (a.old (Finmap.mem_of_lookup_eq_some rd)) z.1.1.symm z.2.1.symm,a.loc _ k _ rd]
  · intro w n
    rcases Finset.mem_insert.mp n with rfl|k
    · rw [mount,Finmap.lookup_insert_of_ne _
        (show w.cache ≠ u.addr from fun e => fr (e ▸ a.old ca)),
        Finmap.lookup_insert_of_ne _ (graph.separate m m).1.symm,Finmap.lookup_insert]
    have z := away graph sub m out w k
    rw [keep (Finmap.mem_of_lookup_eq_some (a.cache _ k)) z.1.2.symm z.2.2.symm,a.cache _ k]
  intro j n d
  obtain ⟨b,c⟩ := d v (Finset.mem_insert_self ..)
  exact (keep (a.old n) b c).trans (a.keep j n (fun w k => d w (Finset.mem_insert_of_mem k)))

end DCH.Unified.Merger.DisjointCore.Placement
