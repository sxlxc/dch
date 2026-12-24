module

public import DCH.Parametric.CascadeStage

/-! The post-update trees consumed by public queries are exactly the
ones produced by the mutable rank carry or the single addressed patch. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def treeReports (trees : List Tree) := trees.flatMap (fun t => reports none none (sequence t))

theorem payload_trees {h} (vs : List (View h)) : payloads vs=treeReports (vs.map View.tree) := by
  rw [payloads,treeReports,List.flatMap_map]; rfl

theorem store_payloads {σ rep h dep} (s : Store (σ := σ) rep dep) (ok : s.Valid h) :
    payloads (s.views ok)=treeReports (s.head.ranks.flatten.map s.chunks.get) := by
  rw [payload_trees,Store.views,List.map_map]; rfl

theorem add_layout {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (g h : ℕ)
    (p : Point) (v : Added rep d) (done : (s.add hs g h p).ret=some v)
    (nd : (s.head.ranks.flatten++s.head.free).Nodup) :
    let one := (build s.fresh h [p]).ret
    let pub := publish h s.chunks one.next one.tree s.head.ranks v.primary.births
    let q := plan g s.head.ranks
    v.store.head.ranks.flatten.map v.store.chunks.get = pub.tree::(q.first++q.tail.flatten).map s.chunks.get := by
  let q := plan g s.head.ranks
  let one := (build s.fresh h [p]).ret
  have origin := add_origin hs s g h p v done
  obtain ⟨pEq,_,_,_⟩ := readJournal_ok hs g 0 s.head.blocks ((BlockState.primary hs).singleton p).ret s.head.ranks
  cases pool : q.retired++s.head.free with
  | nil => simp [Store.add,show plan g s.head.ranks=q from rfl,pool] at done
  | cons r free =>
    have raw := origin.1
    have ranks : v.primary.head.ranks=q.finish r := by
      simp only [Head.insert,pEq,show plan g s.head.ranks=q from rfl,pool,Option.some.injEq] at raw
      exact (congrArg (fun z : Insertion rep d => z.head.ranks) raw).symm
    let pub := publish h s.chunks one.next one.tree s.head.ranks v.primary.births
    have slots : v.store.chunks=(putCatalog s.chunks q.retired r pub.tree).ret := by
      simp only [Store.add,origin.1,show plan g s.head.ranks=q from rfl,pool,Option.some.injEq] at done
      exact (congrArg (fun z : Added rep d => z.store.chunks) done).symm
    change _=pub.tree::(q.first++q.tail.flatten).map s.chunks.get
    rw [←origin.2.1,ranks,flatten_finish,slots,List.map_cons]
    have written := (putCatalog_ok s.chunks q.retired r pub.tree).1
    rw [written,ite_eq_left rfl]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro i hi
    have pre : s.head.ranks.flatten=q.retired++(q.first++q.tail.flatten) := by simpa [q,List.append_assoc] using plan_partition g s.head.ranks
    have previous := pre ▸ (List.nodup_append.mp nd).1
    have new_ := (allocate_partition g s.head.ranks s.head.free r free pool).nodup_iff.mpr nd
    rw [flatten_finish] at new_
    have old : i ∉ q.retired := fun m => (List.nodup_append.mp previous).2.2 i m i hi rfl
    have other : i≠r := fun e => (List.nodup_cons.mp (List.nodup_append.mp new_).1).1 (e ▸ hi)
    simp [written,old,other]

theorem erase_layout {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (h : ℕ)
    (own : s.head.Owned) (i : Address) (v : Removed rep d) (done : (s.remove hs h own i).ret=some v) :
    ∀ r, v.store.chunks.get r=if r=v.primary.slot then (v.patch.map Patch.tree).getD (s.chunks.get r) else s.chunks.get r := by
  cases head : (s.head.erase hs own i).ret with
  | none => simp [Store.remove,head] at done
  | some z =>
    cases hit : z.hit <;> simp only [Store.remove,head,hit,Bool.false_eq_true,ite_false,ite_true,Option.some.injEq] at done <;>
      subst v <;> intro r <;> simp [Cache.get_put]

end DCH.Parametric.Outer.Catalog
