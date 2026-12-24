module

public import DCH.Unified.Merger.PhysMergerImpl.Representation
public import DCH.Unified.Merger.MergerReplaceCycle.Representation
public import DCH.Unified.Merger.MergerReplace.ReportSlice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open PerturbBridge PointerBridgeSearch
open MergerReplaceCycle (Accounts partition_of_forest)

namespace PhysRep
variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {h : Rows 10}
    (rep : PhysRep d dir I loc phi h)
include rep

/-- Recover the actual open and closed reserves, including every descriptor,
and both padded search chains in the very same heap. -/
theorem views :
    Accounts d I loc phi h ∧
    ∃ xs ys a b root, h.lookup dir = some (header root xs ys) ∧
      PtrChainStored h (Search.atAddr xs) (Search.model (west I)) a ∧
      PtrChainStored h (Search.atAddr ys) (Search.model (east I)) b := by
  obtain ⟨root,g,l,r,xs,ys,idx,x,y,dr,dl,n,rfl⟩ := rep.parts
  have inc : Seed.Contains (r ∪ (l ∪ g)) ((r ∪ (l ∪ g)).insert dir (header root xs ys)) :=
    fun i _ lk => (Finmap.lookup_insert_of_ne _ (fun (e : i = dir) =>
      n (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩))).trans lk
  obtain ⟨band,base,zs,p,_,bands,forest,left,right,sz,rfl,rfl⟩ := idx.parts
  obtain ⟨u,v,part,eq⟩ := partition_of_forest forest
  obtain ⟨a,ha⟩ := x.onHeap (fun _ _ lk => inc _ _ (under dr
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)))
  obtain ⟨b,hb⟩ := y.onHeap (fun _ _ lk => inc _ _
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk))
  exact ⟨⟨base,band,root,zs,u,v,g,bands,part,
    fun _ _ lk => inc _ _ (under dr (under dl lk)),left,right,sz,by rw [eq];rfl⟩,
    xs,ys,a,b,root,Finmap.lookup_insert _,ha,hb⟩

theorem core : ∃ root owned, CoreRep d root I loc owned ∧ Seed.Contains owned h := by
  obtain ⟨_,_,_,_,_,_,idx,_,_,dr,dl,n,rfl⟩ := rep.parts
  obtain ⟨_,_,_,_,_,bands,f,_⟩ := idx.parts
  obtain ⟨_,_,_,_,_,base,inc⟩ := bands.core
  refine ⟨_,_,base,?_⟩
  intro i row lk
  have l := under dr (under dl (f.contains _ _ (inc _ _ lk)))
  exact (Finmap.lookup_insert_of_ne _ (fun (e : i = dir) =>
    n (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l

theorem visible : Copy.Source h (.report 5) (I.visible.map (Report.shell d loc)) := by
  obtain ⟨_,_,base,inc⟩ := rep.core
  obtain ⟨A,B,out,_,_,load,_,sub,vis,rfl,_,_,src⟩ := base.graph
  have eq : I.visible.map (Report.shell d (table out)) = out := by
    rw [← vis,List.map_map]
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro c m
    change Cell.mk ((table out).locate c.point) (d.base c.point) c.point = c
    rw [← table_named vis c m,← load.info.2.2.2.2.1 c (sub m)]
  rw [eq]
  apply reportSource_mono src
  intro c m
  obtain ⟨v,lk,_⟩ := MergerBands.Update.read_report src c m
  exact (inc _ _ lk).trans lk.symm

end PhysRep

end DCH.Unified.Merger.PhysMergerImpl
