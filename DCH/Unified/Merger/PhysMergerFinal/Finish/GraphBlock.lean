module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteRefs
import Mathlib.Tactic

/-! Recover the ownership partition of each site directly from its physical bound, tree and optional owner rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

theorem empty (a : Inventory g []) : g = ∅ := by
  apply Finmap.ext_lookup
  intro i
  simp [Finmap.lookup_eq_none,←Finmap.mem_keys,a.keys]

theorem peel (a : Inventory g (i::ns)) (sub : HeapSub g h) (rd : h.lookup i = some r) :
    ∃ k : Heap, g = k.insert i r ∧ i ∉ k ∧ HeapSub k h ∧ Inventory k ns := by
  have lk := a.read sub List.mem_cons_self rd
  have fresh := List.nodup_cons.mp a.simple
  refine ⟨g.erase i,?_,by simp,?_,Inventory.from_keys ?_ fresh.2⟩
  · apply Finmap.ext_lookup
    intro j
    by_cases eq : j = i
    · subst j;rw [Finmap.lookup_insert,lk]
    rw [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_erase_ne eq]
  · intro j row hit
    by_cases eq : j = i
    · subst j;rw [Finmap.lookup_erase] at hit;contradiction
    rw [Finmap.lookup_erase_ne eq] at hit
    exact sub j _ hit
  rw [Finmap.keys_erase,a.keys,List.toFinset_cons,Finset.erase_insert
    (List.mem_toFinset.not.mpr fresh.1)]

theorem optional {val : Option ℕ} (a : Inventory g val.toList) (sub : HeapSub g h)
    (look : ∀ i ∈ val, ∃ row, h.lookup i = some row ∧ row 9 = .nil) :
    leaf.owns (optPtr val) g := by
  cases val with
  | none => rw [empty a]; exact Chain.nil
  | some i =>
    obtain ⟨_,lk,e⟩ := look _ rfl
    obtain ⟨k,eq,fresh,_,tail⟩ := peel (ns:=[]) a sub lk
    have emp := empty tail
    rw [eq,←Finmap.empty_union (s₁:=k.insert i _)]
    refine Chain.cons rfl ?_ fresh (emptySep _)
    rw [e,emp]
    exact Chain.nil

def boundIds (u : BoundRec) := u.addr :: (u.line.map Line.addr).toList

theorem owns_bound {u : BoundRec} (a : Inventory g (boundIds u)) (sub : HeapSub g h)
    (ok : u.stored x h) : bounds.owns (.ptr u.addr) g := by
  obtain ⟨k,eq,fresh,s,tail⟩ := peel a sub ok.2.1
  have own : leaf.owns (optPtr (u.line.map Line.addr)) k := by
    apply optional tail s
    intro i m
    obtain ⟨l,n,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨_,(ok.2.2 _ n).2.2.1,rfl⟩
  have dis : k.Disjoint ((∅ : Heap).insert u.addr (boundRow u)) := by
    rw [rows_disjoint_iff_keys,keys_insert_eq]
    simpa [Finset.disjoint_singleton_right,Finmap.mem_keys] using fresh
  rw [eq,← Finmap.empty_union (s₁:=k),rows_insert_union fresh,rows_union_comm (rows_disjoint_comm dis)]
  exact Chain.cons ⟨k,∅,Finmap.union_empty.symm,rows_disjoint_comm (emptySep _),own,rfl⟩
    Chain.nil (show u.addr ∉ (∅ : Heap) by simp [← Finmap.mem_keys]) dis

theorem block (res : Resident x h d) (m : z ∈ x.archive d)
    (sub : HeapSub g h) (a : Inventory g z.ids.tail) : Archive.Block z g := by
  refine ⟨a,?_⟩
  have inv : Inventory g (boundIds z.lo ++ (boundIds z.hi ++
      (z.storage.keys.toList ++ (z.owner.map OwnerRec.addr).toList))) := by
    refine ⟨?_,?_⟩
    · rw [a.keys]
      ext i
      simp [SiteData.ids,boundIds]
      rw [or_comm (a:= ∃ a, z.owner = some a ∧ a.addr = i)]
    rw [a.count]
    simp [SiteData.ids,boundIds]
    omega
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  let z := (x.archive d)[i]
  obtain ⟨_,lo,hi',_,own⟩ := res.rows i hi
  obtain ⟨_,_,⟨colors,tr⟩,storage,_⟩ := res.trees _ (List.getElem_mem hi)
  obtain ⟨l,a,one,l₀,ia⟩ := inv.split
  obtain ⟨u,b,two,u₀,ib⟩ := ia.split
  obtain ⟨c,y,three,c₀,y₀⟩ := ib.split
  have sa := split_right sub one
  have sb := split_right sa two
  have eq : c = z.storage := Log.equal (split_left sb three) storage
    (by simpa using c₀.keys)
  have last : leaf.owns (optPtr (z.owner.map OwnerRec.addr)) y := by
    apply optional y₀ (split_right sb three)
    intro j n
    obtain ⟨o,k,rfl⟩ := Option.map_eq_some_iff.mp n
    exact ⟨_,(own o k).1,rfl⟩
  intro p q
  refine ⟨l,a,one.eq,one.sep,owns_bound l₀ (split_left sub one) lo,
    u,b,two.eq,two.sep,owns_bound u₀ (split_left sa two) hi',c,y,three.eq,three.sep,
    ?_,y,∅,Finmap.union_empty.symm,rows_disjoint_comm (emptySep _),last,rfl⟩
  rw [eq]
  exact ⟨_,_,_,tr⟩

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
