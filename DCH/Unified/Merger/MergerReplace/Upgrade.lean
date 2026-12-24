module

public import DCH.Unified.Merger.MergerReplace.Reclaim
public import DCH.Unified.Merger.MergerReplace.Push
public import DCH.Unified.Merger.MergerReplace.Budget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Build

def start : Step regs 10 := .seqList [.copy 9 14,.read 9 0 9,.clear 10]

theorem enter {s : State} {band root : ℕ} {h frame : Rows 10} {r : Row}
    (ptr : s.reg 9 = .ptr band) (heap : s.heap = h ∪ frame) (sep : h.Disjoint frame)
    (lk : h.lookup band = some r) (hd : r 0 = .ptr root) :
    ∃ t, (start.toRoutine 8).Runs s t 5 s.size ∧ Ready t band root h frame [] 0 h ∧
      t.reg 0 = s.reg 0 ∧ t.size = s.size := by
  have rd : s.heap.lookup band = some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  let t := ((s.put 14 (.ptr band)).put 9 (.ptr root)).put 10 .nil
  have ev : start.exec s = some t := by
    simp +decide [start,Step.seqList,Step.exec,t,ptr,rd,hd,Store.put]
  refine ⟨t,(Step.sound _ _ ev).1,⟨heap,sep,?_,?_,?_⟩,?_,rfl⟩
  · rw [show t.reg 10 = .nil by simp [t,Store.put]]; exact .nil
  all_goals simp +decide [t,Store.put]

def initial (I : Inputs) : List Segment := [⟨true,I.right⟩,⟨false,I.left⟩]

theorem finish {s : State} {band root p : ℕ} {base frame owned : Rows 10}
    {I : Inputs} {loc : LocatorTable} {d : Directory}
    (a : Ready s band root base frame (initial I) p owned)
    (b : CertifiedBands d band I loc base) (legal : I.Legal)
    (stored : DirStored10 d frame I.points) :
    ∃ dir, s.reg 10 = .ptr dir ∧ IndexRep d dir I loc (potential I (selectedOrigins I) p) owned := by
  have e : ∃ i, s.reg 10 = .ptr i := by
    have t := a.trees
    generalize s.reg 10 = w at *
    cases t with
    | cons => exact ⟨_,rfl⟩
  obtain ⟨dir,ptr⟩ := e
  refine ⟨dir,ptr,legal,⟨band,base,initial I,p,selectedOrigins I,b,ptr ▸ a.trees,?_,?_,?_,rfl,rfl⟩,?_⟩
  · simp [initial,chain]
  · simp [initial,chain]
  · simp [initial,mass];omega
  intro q m hit
  obtain ⟨_,l,_⟩ := stored.1 q m
  exact a.sep _ (Finmap.mem_keys.mp hit) (Finmap.mem_iff.mpr ⟨_,l⟩)

end Build

/-- Preserve the old directory under field zero and publish the two new
handles. The report register and all rows of the incoming heap survive. -/
def indexRoutine : Code :=
  .seq 8 (Build.start.toRoutine 8) (.seq 8 (Build.add false) (.seq 8 (Build.add true) (rCopy 10 9)))

theorem indexRoutine_runs {d : Directory} {band : ℕ} {I : Inputs} {loc : LocatorTable}
    {base frame : Rows 10} (s : State) (b : CertifiedBands d band I loc base)
    (legal : I.Legal) (heap : s.heap = base ∪ frame) (sep : base.Disjoint frame)
    (stored : DirStored10 d frame I.points) (ptr : s.reg 9 = .ptr band) :
    ∃ t owned dir phi work,
      indexRoutine.Runs s t work (treeCap*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 ∧ Seed.Contains s.heap t.heap ∧
      (∃ r, owned.lookup dir = some r ∧ r 0 = .ptr band ∧ Seed.Contains base owned) ∧
      IndexRep d dir I loc phi owned ∧ work + phi ≤ treeCap*(1+I.left.length+I.right.length) := by
  obtain ⟨root,core,r,lk,hd,rep,inc⟩ := b.core
  obtain ⟨u,init,a,first,size⟩ := Build.enter ptr heap sep lk hd
  obtain ⟨v,mid,x,k,left,l,fv,cx⟩ := Build.add_runs false legal rep inc a
  obtain ⟨y,owned,z,w,right,g,fy,cz⟩ := Build.add_runs true legal rep inc l
  simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at left right g cx cz
  obtain ⟨dir,addr,ready⟩ := Build.finish g b legal stored
  have cap := Build.peak (frame:=frame) (n:=s.size)
    (by rw [Store.size,heap,rows_union_card sep]) b.size
  have sz := left.output_size
  have sy := right.output_size
  have run := Routine.seq_runs 8 init
    (Routine.seq_runs 8 left (Routine.seq_runs 8 right (rCopy_runs y 10 9)))
  refine ⟨_,owned,dir,_,_,run.mono le_rfl (by omega),g.heap,g.sep,?_,?_,?_,?_,ready,Build.paid cx cz (selectedOrigins I)⟩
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

end DCH.Unified.Merger.MergerReplace
