module
public import DCH.Unified.Merger.DisjointCoreCreate.CutPair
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

open SymbolicCreate
open TieBookWrapper (Split rightRead)
namespace Cuts

def body : TieBookWrapper.Code := .seq 8 pair emit
def loop := repeatWhileNeq 1 4 8 body

variable {s : Mem} {g f : Heap} {vs : List Loc} {cs : List SymShortcut} {ads : List ℕ}
  {acc : List Cut}

def OnLane (vs : List Loc) (c : Cut) := c.left.point ∈ vs.map Loc.point ∧ c.right.point ∈ vs.map Loc.point

theorem loop_runs (part : Split s.heap g f) (src : path f vs)
    (head : s.reg 0 = first vs) (nd : (vs.map Loc.point).Nodup) (nil : s.reg 4 = .nil)
    (sub : (cs.flatMap ends).Sublist (vs.map Loc.point))
    (list : SymShortcutList f (s.reg 1) cs ads) (a : Tape g (s.reg 2) acc true) :
    ∃ t h, ∃ out : List Cut, loop.Runs s t (26*vs.length+58*cs.length+1) (s.size+3*cs.length) ∧
      Split t.heap h f ∧ Tape h (t.reg 2) (out.reverse++acc) true ∧
      out.map Cut.symbolic = cs ∧ ∀ c ∈ out, OnLane vs c := by
  induction cs generalizing s g vs ads acc with
  | nil =>
    obtain ⟨cur,rest⟩ := list
    cases ads with
    | cons => contradiction
    | nil =>
      have stop : s.reg 1 = s.reg 4 := cur.trans nil.symm
      exact ⟨s,g,[],(whileNeq_done (body:=body) (g:=8) stop).mono (by omega) le_rfl,
        part,a,rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨cur,rest⟩ := list
    cases ads with
    | nil => contradiction
    | cons i ads =>
      change s.reg 1 = .ptr i at cur
      obtain ⟨⟨r,l,r',lk,top,bot,n,p,q⟩,tail⟩ := rest
      obtain ⟨y,v,u,ys,one,hp,next_,at_,prev,zero,left,right,mv,mu,pv,pu,inc,
        path_,uniq,ord,len⟩ := pair_runs (c:=c) (cs:=cs) cur lk top bot p q part src head nd nil sub
      have cache (w) (mw : w ∈ vs) : TaggedPointRow f w.cache w.point := by
        obtain ⟨xs,ys,e⟩ := List.append_of_mem mw
        rw [e] at src
        exact (show path f (w::ys) from drop_path src).2.1
      obtain ⟨z,b,j,laddr,raddr,two,x,tape,start,ptr,empty⟩ := emit_runs (l:=v) (r:=u)
        (by rw [hp];exact part) (by rw [prev];exact a) (at_.trans cur) lk left right (cache _ mv) (cache _ mu)
      obtain ⟨t,h,out,more,split,rows,eq,own⟩ := ih x path_ (start.trans next_) uniq
        (empty.trans zero) ord (ads:=ads) ⟨ptr.trans n,tail⟩ tape
      have ne : s.reg 1 ≠ s.reg 4 := by simp [cur,nil]
      have size : y.size = s.size := by rw [Store.size,hp];rfl
      have sz := two.output_size
      refine ⟨t,h,⟨j,{v with cache := laddr},{u with cache := raddr},noHits⟩::out,(whileNeq_step ne (Routine.seq_runs 8 one two) more).mono
        (by rw [List.length_cons];omega) (by rw [List.length_cons];omega),split,?_,?_,?_⟩
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using rows
      · rw [List.map_cons,eq]
        exact congrArg (· :: cs) (by simp [Cut.symbolic,pv,pu])
      intro d m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨List.mem_map.mpr ⟨_,mv,rfl⟩,List.mem_map.mpr ⟨_,mu,rfl⟩⟩
      exact ⟨List.map_subset _ inc (own _ m).1,List.map_subset _ inc (own _ m).2⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
