module

public import DCH.Unified.Merger.DirectLinks.Open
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
open Splitter (physSplitter)

def Opened (I : Inputs) (dir : ℕ) (base h : Rows 10) :=
  ∃ mid first tail, Added false I.left first tail base base mid ∧
    Added true I.right (.ptr dir) first base mid h

theorem index_open {d : Directory} {band : ℕ} {I : Inputs} {loc : LocatorTable}
    {base frame : Rows 10} (s : State) (b : CertifiedBands d band I loc base)
    (legal : I.Legal) (heap : s.heap = base ∪ frame) (sep : base.Disjoint frame)
    (stored : DirStored10 d frame I.points) (ptr : s.reg 9 = .ptr band) :
    ∃ t owned dir phi work,
      indexRoutine.Runs s t work (treeCap*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 ∧ Seed.Contains s.heap t.heap ∧
      (∃ r, owned.lookup dir = some r ∧ r 0 = .ptr band ∧ Seed.Contains base owned) ∧
      IndexRep d dir I loc phi owned ∧ Opened I dir base owned ∧
      work + phi ≤ treeCap*(1+I.left.length+I.right.length) := by
  obtain ⟨root,core,r,lk,hd,rep,inc⟩ := b.core
  obtain ⟨u,init,a,first,size⟩ := Build.enter ptr heap sep lk hd
  obtain ⟨v,mid,x,k,left,l,fv,cx,ax⟩ := add_open false legal rep inc a
  obtain ⟨y,owned,z,w,right,g,fy,cz,az⟩ := add_open true legal rep inc l
  simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at left right g cx cz ax az
  obtain ⟨dir,addr,ready⟩ := Build.finish g b legal stored
  have cap := Build.peak (frame:=frame) (n:=s.size)
    (by rw [Store.size,heap,rows_union_card sep]) b.size
  have sz := left.output_size
  have sy := right.output_size
  have run := Routine.seq_runs 8 init
    (Routine.seq_runs 8 left (Routine.seq_runs 8 right (rCopy_runs y 10 9)))
  refine ⟨_,owned,dir,_,_,run.mono le_rfl (by omega),g.heap,g.sep,?_,?_,?_,?_,ready,⟨mid,_,_,ax,addr ▸ az⟩,Build.paid cx cz (selectedOrigins I)⟩
  · simp [Store.put,addr]
  · simp +decide [Store.put,fy,fv,first]
  rotate_left
  · obtain ⟨r,rd,link⟩ := Dispose.first (dir:=dir) (addr ▸ g.trees : Forest base band (.ptr dir) (Build.initial I) (physSplitter.scale * z + (physSplitter.scale * x + 0)) owned)
    exact ⟨r,rd,link,g.trees.contains⟩
  change Seed.Contains s.heap y.heap
  rw [heap,g.heap]
  intro i row rd
  by_cases m : i ∈ base
  · rw [Finmap.lookup_union_left m] at rd
    have l := g.trees.contains _ _ rd
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  rw [Finmap.lookup_union_right m] at rd
  exact under g.sep rd


end Start

end DCH.Unified.Merger.DirectLinks
