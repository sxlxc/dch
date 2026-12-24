module

public import DCH.Hull.ChartBucketSeekTable
import Mathlib.Tactic

/-! Registering an allocated page installs the incidence backlink in
field four. This leaves its two owned routing arenas intact, with their
original descriptor and ownership heads. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open NavigationSpliceRepack (localKept hide)
open Incremental.ResidentBase (emptyImage Stored)
open scoped Classical

variable {h k : Rows 6} {c : Config} {u r d a : ℕ} {ord nav : List ℕ}
    {db : DB} {book : Enrol.Book} {v : Fin 6→Word}

theorem alive {i : ℕ} (live : i∈(Arena.clearedRows h ord).keys) : i∈h.keys ∧ i∉ord := by
  rw [Arena.clearedRows_keys] at live
  exact ⟨(Finset.mem_sdiff.mp live).1,fun mem => (Finset.mem_sdiff.mp live).2 (List.mem_toFinset.mpr mem)⟩

theorem enrolled (stored : NavigationRepack.Resident h r d a emptyImage 0 ord nav)
    (rd : h.lookup r=some v) (add : Enrol.Added c u r h k db book v) :
    NavigationRepack.Resident k r d a emptyImage 0 ord nav := by
  obtain ⟨p,row,x,y⟩ := stored.base.ports
  have live := alive (Finmap.mem_of_lookup_eq_some row)
  obtain rfl := Option.some.inj ((localKept _ _ _ _ row).symm.trans rd)
  have next := add.back
  have page := next
  have later : (Arena.clearedRows k ord).lookup r=some (Function.update p 4 (.ptr (book.nodes.address (.head u)))) := by
    rw [Arena.clearedRows_lookup,ite_eq_right live.2];exact page
  have same (j) (hj : j∈(Arena.clearedRows h ord).keys) (ne : j≠r) :
      (Arena.clearedRows k ord).lookup j=(Arena.clearedRows h ord).lookup j := by
    rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup,add.same _ (alive hj).1 ne]
  obtain ⟨_,desc,_⟩ := stored.receipt.head
  have receipt := stored.receipt.move (add.same _ (Finmap.mem_of_lookup_eq_some desc) stored.tip.distinct)
    (fun j hj => add.same _ (stored.receipt.managed.live (List.mem_toFinset.mpr hj))
      (fun eq => live.2 (eq ▸ hj)))
  obtain ⟨hd,hit,typed⟩ := stored.base.header
  have header := same a (Finmap.mem_of_lookup_eq_some hit) stored.base.distinct.symm
  have base : SecondaryHeader.At (Arena.clearedRows k ord) r a emptyImage 0 :=
    ⟨⟨_,later,x,y⟩,⟨_,header.trans hit,typed⟩,Stored.empty _,stored.base.distinct,
      stored.base.resident_external,stored.base.header_external,stored.base.count⟩
  have owner := stored.nav.move header
    (fun j hj => same _ (stored.nav.managed.live (List.mem_toFinset.mpr hj))
      (fun eq => stored.external.1 (eq ▸ hj)))
  obtain ⟨p',pr,edge⟩ := stored.tip.field
  obtain rfl := Option.some.inj (pr.symm.trans row)
  obtain ⟨row',i,read,first,zero,temp⟩ := stored.tip.descriptor
  have kept := PairPage.added_project add (localKept _ _ _ _ row)
  have cut : PageEditMachine.Kept (Arena.project (Arena.clearedRows h ord))
      (Arena.project (Arena.clearedRows k ord)) := by
    intro j z hit
    simp only [Arena.project_lookup,Arena.clearedRows_lookup] at hit ⊢
    split at hit <;> rename_i test
    · contradiction
    · rw [ite_eq_right test];simp only [←Arena.project_lookup] at hit ⊢
      exact kept j z hit
  rw [NavigationPageArena.flat] at temp
  refine ⟨receipt,base,owner,stored.external,⟨_,later,edge⟩,⟨_,_,
    (same _ (Finmap.mem_of_lookup_eq_some read) stored.tip.distinct).trans read,first,zero,?_⟩,
    stored.tip.distinct,stored.tip.external⟩
  rw [NavigationPageArena.flat]
  exact hide cut _ _ _ temp

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
