module
public import DCH.Unified.Merger.PhysMergerStep.Padding
public import DCH.Unified.Merger.DisjointCoreCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open DCH.JoinDelete.Physical (Directory)

def single (p : Point) : Inputs := ⟨[],[p]⟩

theorem single_legal (p : Point) : (single p).Legal ∧ p ∈ (single p).visible ∧
    (⟨[],[]⟩ : Inputs).Legal := by
  have empty : UpperChain ∅ = [] := List.eq_nil_iff_forall_not_mem.mpr
    fun _ m => Finset.notMem_empty _ (upperVertices_subset _ (mem_upperChain.mp m))
  have hv : vertexFinset ({p} : Finset Point) = {p} := by
    ext q
    rw [mem_vertexFinset,Finset.mem_singleton]
    constructor
    · exact fun h => Finset.mem_singleton.mp (upperVertices_subset _ h)
    rintro rfl
    exact (upperVertex_iff_erase (Finset.mem_singleton_self q)).mpr (by simp)
  have one : UpperChain {p} = [p] := by simp [UpperChain,hv]
  simp [Inputs.Legal,single,Inputs.visible,Inputs.points,one,empty]

theorem single_delete (p : Point) :
    PerturbedEdit (single p) ∅ true p [] ⟨[],[]⟩ ∅ false := by
  obtain ⟨old,vis,new⟩ := single_legal p
  have eq : (single p).replace true p [] = ⟨[],[]⟩ := by
    simp [Inputs.replace,Inputs.write,Inputs.side,single,splice]
  have edit : LegalReplace (single p) true p [] := by
    refine ⟨List.mem_cons_self,vis,eq.symm ▸ new,?_⟩
    rw [eq]
    apply upperClosure_mono
    simp [Inputs.side]
  have call := PerturbedEdit.replace old (Tie.Flags.empty _) edit (by simp)
  rw [eq,show Tie.prepare (single p) ∅ true p = ∅ by simp [Tie.prepare,Tie.leader,single]] at call
  exact call

theorem single_call (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s : Opening.Mem),
      CoreRep d r (single p) ∅ u k h ∧ Split s.heap h f ∧
      (mainBank s).reg 0 = .ptr (u p) ∧ (mainBank s).reg 9 = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f ((mainBank s).reg 1) false [] := by
  let d : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let base : Row := fun i => if i.val = 0 then .scalar p.1 else .scalar p.2
  let pkt : Row := fun i => if i.val = 0 then .ptr 0 else .nil
  let f := ((∅ : Heap).insert 1 pkt).insert 0 base
  let start : Store R_core 10 := ⟨fun i => if i.val = 1 then .ptr 1 else .nil,f⟩
  have ds : DirStored10 d f (single p).points := by
    rw [show (single p).points = {p} by simp [single,Inputs.points]]
    refine ⟨?_,by simp⟩
    intro q m
    rw [Finset.mem_singleton.mp m]
    exact ⟨base,Finmap.lookup_insert _,rfl,rfl⟩
  have read : f.lookup 1 = some pkt := by
    unfold f
    rw [Finmap.lookup_insert_of_ne _ (by decide : (1:ℕ) ≠ 0),Finmap.lookup_insert]
  obtain ⟨t,r,u,k,h,_,_,_,rep,out,_⟩ := DisjointCoreCreate.createCore_runs d (single p)
    start f [] [1] (single_legal p).1 rfl ds rfl ⟨rfl,pkt,read,rfl,rfl⟩ (by simp) (by simp)
  obtain ⟨_,_,_,sep,_⟩ := out.parts
  let s : Opening.Mem := ⟨fun i => if i.val = 0 then .ptr (u p) else
    if i.val = 9 then .ptr r else .nil,h ∪ f⟩
  refine ⟨d,r,k,u,h,f,s,rep,⟨rfl,sep⟩,rfl,rfl,ds,?_⟩
  exact fun _ => ⟨[],rfl,by simp [DirStored10]⟩

end DCH.Unified.Merger.PhysMergerStep
