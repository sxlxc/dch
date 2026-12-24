module
public import DCH.Unified.Merger.DisjointCoreCreate.Relabel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Relabel

variable {x : Data} {a : Links} {h g : Heap} {b : Bool} {cs : List Cut}

theorem linked (l : Lane x h b) {xs : List Cut} (e : x.cuts b = xs++cs) :
    Cuts.linked h cs (optPtr (xs.map Cut.addr).getLast?) := by
  induction cs generalizing xs with
  | nil => trivial
  | cons c cs ih =>
    have len : xs.length < (x.cuts b).length := by simp [e]
    have at_ : (x.cuts b)[xs.length] = c := by simp [e]
    have n : next ((x.cuts b).map Cut.addr) xs.length = front (cs.map Cut.addr) := by
      simp only [e,List.map_append,List.map_cons,next,List.getElem?_append_right
        (show (xs.map Cut.addr).length ≤ xs.length+1 by simp),List.length_map]
      cases cs <;> simp [front,optPtr]
    obtain ⟨_,_,lk⟩ := l.cut xs.length len
    have before : prev ((x.cuts b).map Cut.addr) xs.length = optPtr (xs.map Cut.addr).getLast? := by
      rw [prev,e,← List.map_take,List.take_left]
    rw [at_,n,before] at lk
    refine ⟨lk,?_⟩
    simpa [optPtr] using ih (xs:=xs++[c]) (by simp [e])

theorem lane (e : Edited x a h g) (p : Assembled x h) (b : Bool) : Lane (data a x) g b := by
  have l := p.lanes b
  obtain ⟨_,safe,sep⟩ := apart p
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have idx : i < (x.lane b).length := by simpa [data] using hi
    obtain ⟨s,v,k,u,w,m,r⟩ := l.cells i idx
    have in_ := inAll (b:=b) (x:=x) (List.getElem_mem idx)
    rw [addr,show ((data a x).lane b)[i] = loc a (x.lane b)[i] from List.getElem_map ..]
    refine ⟨s,v,(e.fixed _ (safe _ in_).1).trans k,u,w,?_,e.cell _ in_ _ _ _ _ r⟩
    rw [Data.hullLinks,hull];exact m
  · rw [node,addr,point]
    refine ⟨l.tagged.toLayout,?_⟩
    intro i hi
    refine (e.fixed _ ?_).trans (l.tagged.nodeRow i hi)
    obtain ⟨v,m,eq⟩ := List.mem_map.mp (node_mem (x.lane b) hi Loc.node)
    rw [← eq];exact (safe _ (inAll m)).2
  · intro i hi
    have idx : i < (x.cuts b).length := by simpa [data] using hi
    obtain ⟨left,right,lk⟩ := l.cut i idx
    rw [cuts,show ((data a x).cuts b)[i] = cut a (x.cuts b)[i] from List.getElem_map ..]
    have off := sep b _ (List.getElem_mem idx)
    exact ⟨(e.fixed _ (off _ (by simp [Cut.ids,cut,loc]))).trans left,
      (e.fixed _ (off _ (by simp [Cut.ids,cut,loc]))).trans right,
      (e.fixed _ (off _ (by simp [Cut.ids,cut,loc]))).trans lk⟩
  rw [symbolic,cuts]
  have keep := (linked (xs:=[]) l rfl).move (f:=g) (fun c m => e.fixed _ (sep b c m _ List.mem_cons_self))
  apply keep.chain (fun _ _ => id)
  intro c m
  have off := sep b c m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨Cut.tagged ((e.fixed _ (off _ (by simp [Cut.ids]))).trans (l.cut i hi).1),
    Cut.tagged ((e.fixed _ (off _ (by simp [Cut.ids]))).trans (l.cut i hi).2.1)⟩

end Relabel
end DCH.Unified.Merger.DisjointCoreCreate
