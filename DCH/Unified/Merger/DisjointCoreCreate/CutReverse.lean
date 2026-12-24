module
public import DCH.Unified.Merger.DisjointCoreCreate.Extract
public import DCH.Unified.Merger.DisjointCoreCreate.CutTape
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

variable {s : Mem} {g f : Heap} {cs : List Cut} {w : Word}

def points (c : Cut) := [c.left.cache,c.right.cache]

theorem splitIds (cs : List Cut) :
    (cs.flatMap Cut.ids).Perm (cs.map Cut.addr ++ cs.flatMap points) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.flatMap_cons,List.map_cons,List.flatMap_cons,List.cons_append]
    exact List.Perm.cons _ (((ih.append_left (points c)).trans
      (by rw [← List.append_assoc,← List.append_assoc];exact
        (List.perm_append_comm.append_right _))))

theorem revInv {cs : List Cut} (a : Inventory g (cs.flatMap Cut.ids)) :
    Inventory g (cs.reverse.flatMap Cut.ids) := by
  refine ⟨?_,by rw [a.count,Cut.count,Cut.count,List.length_reverse]⟩
  rw [a.keys];ext i;simp

def reverse : TieBookWrapper.Code := reverseSpine 2 2 0 1 8

theorem reverse_runs (x : Split s.heap g f) (a : Tape g (s.reg 2) cs true) :
    ∃ t h, reverse.Runs s t (9*cs.length+5) s.size ∧ Split t.heap h f ∧ Tape h (t.reg 0) cs.reverse := by
  obtain ⟨b,k,part,top,pts⟩ := (a.inv.reorder (splitIds cs)).split
  have eq := x.eq
  have dis := x.sep
  rw [part.eq,Finmap.union_assoc] at eq
  rw [part.eq,rows_disjoint_union_left] at dis
  have sub : HeapSub b g := fun _ _ => part.read
  have same (i) (m : i ∈ cs.map Cut.addr) : b.lookup i = g.lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp
      (top.keys.symm ▸ List.mem_toFinset.mpr m))
    exact rd.trans (part.read rd).symm
  obtain ⟨t,h,go,hp,sep,keys,sp,pres,_⟩ :=
    reverseSpine_runs 2 2 0 1 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) eq (rows_disjoint_union_right.mpr ⟨part.sep,dis.1⟩)
      top.keys top.simple (a.links.mono same)
  rw [List.length_map] at go
  obtain ⟨hk,hf⟩ := rows_disjoint_union_right.mp sep
  have inv := revInv (((top.same keys).join pts hk).reorder (splitIds cs).symm)
  refine ⟨t,h ∪ k,go,⟨by rw [hp,Finmap.union_assoc],rows_disjoint_union_left.mpr ⟨hf,dis.2⟩⟩,
    inv.keys,inv.simple,?_,?_,?_,fun _ m => a.blank _ (List.mem_reverse.mp m)⟩
  · intro c m
    have n := List.mem_reverse.mp m
    have ext : HeapSub k g := split_right (fun _ _ => id) part
    have keep {i r} (l : i ∈ points c) (rd : g.lookup i = some r) :=
      rightRead hk (pts.read ext (List.mem_flatMap.mpr ⟨_,n,l⟩) rd)
    exact ⟨keep List.mem_cons_self (a.points _ n).1,
      keep (by simp [points]) (a.points _ n).2⟩
  · rw [List.map_reverse]
    apply sp.mono
    intro i m
    exact Finmap.lookup_union_left (Finmap.mem_keys.mp
      (by rw [keys,top.keys];simpa using m))
  intro xs c ys e
  obtain ⟨w,lk⟩ := a.rows xs c ys e
  change cs.reverse = _ at e
  have m : c ∈ cs := List.mem_reverse.mp (by rw [e];simp)
  obtain ⟨r,rd,eq⟩ := pres _ _ (top.read sub (List.mem_map_of_mem m) lk)
  refine ⟨r 2,(TieBookWrapper.leftRead rd).trans (congrArg some ?_)⟩
  funext i
  fin_cases i <;> first | rfl | exact eq _ (by decide)

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
