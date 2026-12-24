module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginStage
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

open MergerBands.Gaps MergerInit SymbolicCreate
namespace Origins
variable {B : MergerInit.Retain.Book} {x : Data}

def divide (lo hi : SymX) : List Exit → List SymGap
  | [] => [⟨lo,hi⟩]
  | (x,_)::xs => ⟨lo,x⟩ :: divide x hi xs

def cells (b : Band) := divide b.lo b.hi b.exits

theorem divide_hit (lo hi : SymX) (ms : List Marker) :
    divide lo hi (ms.map hit) = Archive.split lo hi ms := by
  induction ms generalizing lo with
  | nil => rfl
  | cons m ms ih => rw [List.map_cons,hit,divide,Archive.split,ih]

theorem groups_cells (gs : List SymGap) (ms : List Marker) :
    (groups gs ms).flatMap cells = Archive.slice gs ms := by
  induction gs generalizing ms with
  | nil => rfl
  | cons g gs ih => rw [groups,Archive.slice,List.flatMap_cons,ih,cells,divide_hit]

theorem plan_cells (I : Inputs) (b : Bool) :
    (plan I b).flatMap cells = Archive.cells I b := groups_cells ..

theorem divide_snoc (lo hi x y : SymX) (xs : List Exit) :
    divide lo hi (xs++[(x,y)]) = divide lo x xs ++ [⟨x,hi⟩] := by
  induction xs generalizing lo with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨p,q⟩ := z
    rw [List.cons_append,divide,divide,ih,List.cons_append]

variable {h : Heap} {w p : Word} {xs : List Exit}

theorem unroll (a : MergerInit.Retain.Entries B h p xs w) :
    (w = p ∧ xs = []) ∨ ∃ i r x y ys, w = .ptr i ∧ h.lookup i = some r ∧
      MergerInit.Retain.Col B h (r 0) x ∧ MergerInit.Retain.Entries B h p ys (r 2) ∧ xs = ys++[(x,y)] := by
  induction a with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons i r x y xs w lk c rest ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | ⟨j,v,z,t,ys,eq,rd,col,k,q⟩
    · exact ⟨_,_,x,y,[],rfl,lk,c,.nil _,rfl⟩
    exact ⟨_,_,z,t,(x,y)::ys,eq,rd,col,.cons lk c k,by rw [q];rfl⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
