module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Prep
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabLocal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands SymbolicCreate
open RenewPrep
open TieBookWrapper (Heap Mem Split)
open scoped Classical
set_option maxRecDepth 2048

namespace Preparation
variable {j : Fin 10} {high : Bool} {s : Mem} (a : Preparation j high s)

/-- The preparation retains both input slices and adds a disjoint scratch bank. -/
theorem heap_split :
    ∃ scratch, Split a.output.heap scratch (detached a.retired a.cs ∪ trimmed a.base a.vs) := by
  let b := a.input
  obtain ⟨x,cutRun,cutPart,_,_,_,_⟩ :=
    collectCuts_runs (s:=⟨a.c.reg,s.heap⟩) j b.initial b.owned b.cuts b.entry
      ⟨b.boundary.cursor,b.boundary.back,b.boundary.tail⟩ b.rootReg b.postReg b.cutNil
  obtain ⟨y,laneRun,lanePart,_,_,_⟩ := trim_runs (s:=⟨a.l.reg,x.heap⟩) cutPart b.next b.laneLast b.laneNil
  obtain ⟨z,scanRun,⟨scratch,scanPart,_⟩⟩ :=
    scratchRoutine_runs (v:=⟨a.v.reg,y.heap⟩) (Split.baseSub lanePart)
      ⟨b.scratch.lane,b.scratch.vertices,b.scratch.points,b.scratch.markers,b.scratch.guards,b.scratch.gaps⟩
  have tail := Banks.runs gapOut laneRun scanRun
  have full := Banks.runs (Banks.right 16 _ gapOut) cutRun tail
  let r := (Banks.store x.reg (Banks.store y.reg z.reg z.heap).reg z.heap).reg
  have run := Routine.seq_runs (retirePort 8)
    ((workRoutine j high).bank_runs (fun _ => .nil) full) (loadArgs_runs r z.heap)
  change (prepareRenew j high).Runs (Banks.store a.work.reg (fun _ => .nil) s.heap) _ _ _ at run
  obtain ⟨_,eq₁,c₁,_,_⟩ := a.spec.1.call
  obtain ⟨_,eq₂,c₂,_,_⟩ := run.call
  have out := eq₁.symm.trans ((congrArg _ (c₁.unique c₂).1).trans eq₂)
  exact ⟨scratch,(congrArg Store.heap out).symm ▸ (lanePart.eq ▸ scanPart)⟩

/-- The only in-place writes of a renewal preparation are the two cut
fences and the lane tail. Scratch allocation leaves existing rows intact. -/
def writeRows : Finset ℕ :=
  ((a.cs.map Cut.addr).head?.toList ++ (a.cs.map Cut.addr).getLast?.toList ++
    (laneTail a.vs).toList).toFinset

theorem agrees {xs : Finset ℕ} (live : xs ⊆ s.heap.keys) (apart : Disjoint xs a.writeRows) :
    Agrees s.heap a.output.heap xs := by
  obtain ⟨scratch,split⟩ := a.heap_split
  intro i m
  have off := fun n => Finset.disjoint_left.mp apart m n
  have tail : (a.cs.map Cut.addr).getLast? ≠ some i := by
    intro e
    exact off (by simp [writeRows,e])
  have head : (a.cs.map Cut.addr).head? ≠ some i := by
    intro e
    exact off (by simp [writeRows,e])
  have lane : laneTail a.vs ≠ some i := by
    intro e
    exact off (by simp [writeRows,e])
  have keys : (detached a.retired a.cs ∪ trimmed a.base a.vs).keys = s.heap.keys := by
    rw [a.input.initial.eq, Finmap.keys_union, Finmap.keys_union]
    simp [detached,trimmed]
  have alloc : i ∉ scratch := fun n => split.sep _ n (Finmap.mem_keys.mp (keys.symm ▸ live m))
  rw [split.eq, Finmap.lookup_union_right alloc, a.input.initial.eq]
  by_cases old : i ∈ a.retired
  · have here : i ∈ detached a.retired a.cs := by
      simpa only [← Finmap.mem_keys, detached, updField_keys] using old
    rw [Finmap.lookup_union_left old, Finmap.lookup_union_left here, detached,
      updField_lookup_ne _ _ head, updField_lookup_ne _ _ tail]
  · have there : i ∉ detached a.retired a.cs := by
      simpa only [← Finmap.mem_keys, detached, updField_keys] using old
    rw [Finmap.lookup_union_right old, Finmap.lookup_union_right there, trimmed, updField_lookup_ne _ _ lane]

theorem preserves_slab {p : Slab.Plan} {b tmp f : Heap}
    (ready : Slab.Footprint p s.heap b tmp f)
    (apart : Disjoint (Slab.readRows p b tmp f) a.writeRows) :
    ∃ f', Slab.Ready p a.output.heap f' :=
  Slab.Ready.frame_preserve ready (a.agrees ready.live apart)

end Preparation

/-- The right preparation preserves the left slab when its in-place writes
avoid the left slab's read footprint. Fresh scratch is allocated disjointly. -/
theorem preparedSlabs {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) {b tmp f : Heap}
    (left : Slab.Footprint l.plan l.output.heap b tmp f)
    (apart : Disjoint (Slab.readRows l.plan b tmp f) r.writeRows) :
    ∃ fL fR, Slab.Ready l.plan r.output.heap fL ∧ Slab.Ready r.plan r.output.heap fR := by
  obtain ⟨fL,ready⟩ := r.preserves_slab left apart
  exact ⟨fL,_,ready,r.spec.2.2.2.2.2.2.2⟩

#print axioms Preparation.heap_split
#print axioms Preparation.preserves_slab
#print axioms preparedSlabs

end DCH.Unified.Merger.PhysMergerFinal.BackChain
