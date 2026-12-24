module

public import DCH.Unified.Merger.PhysMergerImpl.Resident
public import DCH.Unified.Merger.PhysMergerImpl.Views
public import DCH.Unified.Merger.MergerReplaceCycle.Sources
import all DCH.Unified.Merger.MergerReplaceCycle.Sources
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Source
open MergerReplace.Splice
open MergerReplaceCycle.Shared

variable {a b : Cut} {h f : Rows 10}

open CertRefine.Release (Thread ids cache reachable)

variable {d : Directory} {root dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {xs : List Cell}

theorem coreView (rep : Resident d dir I loc phi h) :
    ∃ root A B out raw g, Route h dir root ∧ Loaded d I A B raw ∧ Changed raw g ∧
      out ⊆ A ++ B ∧ out.map Cell.point = I.visible ∧ loc = table out ∧ root ∉ g ∧
      Seed.Contains g h ∧ h.lookup root = some (directoryRow (head A) (head B) (head out)) := by
  obtain ⟨index,x,headerRow,idx,sub,headRead,headLink⟩ := rep.parts
  obtain ⟨band,_,_,_,_,bands,forest,_⟩ := idx.parts
  obtain ⟨row,rd,hd⟩ := Dispose.first forest
  obtain ⟨root,_,link,lk,ptr,core,inc⟩ := bands.core
  have route : Route h dir root :=
    ⟨index,band,_,row,link,headRead,headLink,
      sub _ _ rd,hd,sub _ _ (forest.contains _ _ lk),ptr⟩
  obtain ⟨A,B,out,raw,g,load,chg,contained,vis,rfl,free,rfl,_⟩ := core.graph
  have more : Seed.Contains g h := by
    intro i v l
    exact sub _ _ (forest.contains _ _ (inc _ _ ((Finmap.lookup_insert_of_ne _
      (fun (e : i = root) => free (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l)))
  have headRow := sub _ _ (forest.contains _ _ (inc _ _ (Finmap.lookup_insert _)))
  exact ⟨root,A,B,out,raw,g,route,load,chg,contained,vis,rfl,free,more,headRow⟩

theorem sources (rep : Resident d dir I loc phi h) (exposed : p ∈ I.visible)
    (left : p ∈ I.left) (right : p ∈ I.right) :
    ∃ root u v is js, Route h dir root ∧
      Source h root false (d.base p) u I.left.length is ∧
      Source h root true (d.base p) v I.right.length js ∧ List.Disjoint is js ∧
      (loc.locate p = u ∨ loc.locate p = v) := by
  obtain ⟨root,A,B,out,raw,g,route,load,chg,contained,vis,rfl,free,more,headRow⟩ := Source.coreView rep
  obtain ⟨ta,tb,eq,nd⟩ := reachable load chg
  have absent : root ∉ ids (cache g) A ++ ids (cache g) B := by
    rw [← List.mem_toFinset,eq];exact free
  rw [List.mem_append,not_or] at absent
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
  obtain ⟨a,b,rfl,sep,ca,cb⟩ := load.parts
  obtain ⟨u,_,_,sa,ua⟩ := MergerReplaceCycle.Shared.source (I:=I) (side:=false) ca (fun _ _ => under sep) chg more headRow
    (by simp [Seed.field,directoryRow]) absent.1 ta na rep.legal rep.base_disjoint.2 left
  obtain ⟨v,_,_,sb,ub⟩ := MergerReplaceCycle.Shared.source (I:=I) (side:=true) cb
    (fun _ _ e => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e)).trans e)
    chg more headRow (by simp [Seed.field,directoryRow]) absent.2 tb nb rep.legal rep.base_disjoint.2 right
  refine ⟨root,u.addr,v.addr,_,_,route,sa,sb,fun _ i j => dis _ i _ j rfl,?_⟩
  rw [← vis] at exposed
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp exposed
  rw [← table_named vis c m]
  exact (List.mem_append.mp (contained m)).imp
    (fun k => congrArg Cell.addr (ua c k rfl)) (fun k => congrArg Cell.addr (ub c k rfl))


end Source

end DCH.Unified.Merger.PhysMergerImpl
