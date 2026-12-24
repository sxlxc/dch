module

public import DCH.Unified.Merger.DirectLinks.Streams
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
open Release (Thread cache)
open FingerTree24Mut (Item)
open Paint (start Stream)
open PerturbBridge
open MergerInit (source)

variable {d : Directory} {I : Inputs} {side : Bool} {h g raw b tree index : Rows 10}
    {cs : List Cell} {ads : List ℕ} {items : List Item} {w : Word} {p : ℕ}

theorem assemble (rep : ChainRep d (Seed.label side) (I.side side) cs g)
    (sub : Seed.Contains g raw) (chg : Changed raw b) (inc : Seed.Contains b h)
    (th : Thread b (cache b) cs) (sp : Bypass.Paired index (source I side) ads)
    (inside : Seed.Contains index h) (free : index.Disjoint b)
    (shape : Splitter.OpenShape w items p tree) (data : Seed.Payloads h side (I.side side) items)
    (child : Seed.Contains tree h) (away : tree.Disjoint b) :
    ∃ xs z, Aligned d h side cs (cache b) xs ∧ Lane h I side xs ∧ Stream h z xs ∧
      (∀ a ∈ xs, a.node ∉ b ∧ a.leaf ∉ b) ∧ Splitter.firstPtr items = start Site.leaf .nil xs ∧
      ∃ i j u v, Search.front ads = .ptr i ∧ h.lookup i = some u ∧ u 4 = .ptr j ∧
        h.lookup j = some v ∧ v 4 = start Site.node z xs := by
  have len : ads.length = (I.side side).length+4 := by
    rw [sp.len]
    cases side <;> simp [source,west,east,wrap,Inputs.side]
  obtain ⟨i,j,nodes,k,l,rfl,n⟩ := split_four len
  have points := congrArg List.length rep.points
  rw [List.length_map] at points
  have size : items.length = (I.side side).length := List.Forall₂.length_eq data
  obtain ⟨xs,a,eq,f⟩ := align (nodes:=nodes) (leaves:=items.map Item.addr)
    th inc (detail rep sub chg inc) (n.trans points.symm) (by rw [List.length_map,size,points])
  obtain ⟨leaf,mem⟩ := run_of_tree shape child
  obtain ⟨_,u,rd,edge,v,lk,tail⟩ := sp.spine
  have node := run_of_spine (ads:=nodes) (i:=k) (j:=l) tail inside
  refine ⟨xs,.ptr k,a,⟨a.points.trans rep.points,a.path,fun z m =>
    ⟨(a.detail z m).2.1,(a.detail z m).2.2.1⟩,⟨index,i,j,k,l,inside,by rw [eq];exact sp⟩,
    ⟨w,items,p,tree,child,shape,data,f.symm⟩⟩,
    stream a.path (fun _ m => (a.detail _ m).1) (by rw [eq];exact node) (by rw [f];exact leaf),
    ?_,?_,i,j,u,v,rfl,inside _ _ rd,?_,inside _ _ lk,?_⟩
  · intro x m
    have mn : x.node ∈ nodes := eq ▸ List.mem_map_of_mem m
    exact ⟨free _ (Finmap.mem_keys.mp (sp.spine.mem_keys _
      (.tail _ (.tail _ (List.mem_append_left _ mn))))),
      away _ (mem _ (f ▸ List.mem_map_of_mem m))⟩
  · cases xs <;> cases items <;> simp [Splitter.firstPtr,start] at f ⊢
    all_goals first | rfl | (rw [f.1];rfl)
  · exact edge
  rw [first tail,← eq]
  cases xs <;> rfl

end Start

end DCH.Unified.Merger.DirectLinks
