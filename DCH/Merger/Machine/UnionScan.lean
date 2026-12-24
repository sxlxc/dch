module

public import DCH.FingerTree.Link
public import DCH.Merger.Machine.MergeRun
public import DCH.Merger.Machine.StaticScan
import Mathlib.Tactic

/-! A single finite program that merges the two physical input chains
and computes their exact upper hull in place. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.UnionScan
open PointerMachine FingerTree.Code FingerTree.Code.Flow

abbrev mergeCode := instruction MergeMachine.blocks
abbrev scanCode := instruction ScanMachine.blocks
abbrev text_ := Link.thenCode mergeCode scanCode (entry ScanMachine.blocks 0)
abbrev initial (m : Memory) := Link.liftState text_ (Link.left _) (MergeMachine.At 0 m)
abbrev final_ (n : Memory) := Link.liftState text_ (Link.right _) (ScanMachine.At 9 n)

/-- The supplied lists are ordered but their points can coincide in
either coordinate or share base addresses. Shell addresses are unique. -/
theorem run_local (A B : List Cell) (m : Memory) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (left : m.regs 0=head A) (right : m.regs 1=head B) (acc : m.regs 2=.nil) (null : m.regs 3=.nil)
    (distinct : MergeMachine.Unique (A++B))
    (ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1)) :
    ∃ n : Memory, ∃ out : List Cell,
      Trace (withCode text_) (initial m) (final_ n) (60*(A.length+B.length)+12) m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ Chain n.heap 1 A ∧ Chain n.heap 1 B ∧ Chain n.heap 5 out ∧
      n.regs 1=head out ∧ out ⊆ A++B ∧ out.map Cell.point=UpperChain ((A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset) ∧
      (∀ i j, j≠5 → j≠6 → FingerTree.Code.read n.heap i j=FingerTree.Code.read m.heap i j) ∧
      ∀ i,i∉(A++B).map Cell.addr → n.heap.lookup i=m.heap.lookup i := by
  let M := MergeMachine.merge A B
  obtain ⟨t,merge⟩ := MergeMachine.walk A B [] m a b trivial left right acc null (by simpa using distinct)
  have perm : M.Perm (A++B) := List.merge_perm_append _
  have unique := (perm.map Cell.addr).nodup_iff.mpr distinct
  have len : M.length=A.length+B.length := perm.length_eq.trans (List.length_append ..)
  have ord : (M.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1) := by
    apply List.pairwise_map.mpr
    change List.Pairwise (fun p q => p.point.1 ≤ q.point.1) (List.merge A B _)
    have aa := List.pairwise_map.mp ordA
    have bb := List.pairwise_map.mp ordB
    simpa using List.pairwise_merge (le:=fun (p q : Cell) => decide (p.point.1 ≤ q.point.1))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact fun p q => le_total p.point.1 q.point.1) A B
      (by simpa using aa) (by simpa using bb)
  have source : Chain t.heap 6 M.reverse := by simpa [M] using merge.source
  have cur : t.regs 0=head M.reverse := by simpa [M] using merge.start
  obtain ⟨n,walk,frame,top,stack,elsewhere⟩ := ScanMachine.walk_framed M.reverse [] t source trivial cur merge.empty merge.null
    (by simpa [List.map_reverse] using unique) (by simp [ScanMachine.Apart])
  have eq := ScanMachine.roll_reverse M
  have shape := congrArg Prod.fst eq
  have count := congrArg Prod.snd eq
  have bound := Scan.visits_le (M.map Cell.point)
  change (ScanMachine.roll M.reverse []).2=_ at count
  have arc := Link.first scanCode (entry ScanMachine.blocks 0) merge.run
  have swap := Link.transfer mergeCode scanCode (entry ScanMachine.blocks 0) (MergeMachine.At 7 t)
    (halt MergeMachine.blocks (b:=7) rfl rfl t)
  have whole := (arc.then_ swap).then_ (Link.second mergeCode _ walk)
  have same := merge.frame.1
  have cost : 11*(A.length+B.length)+10+1 + (M.reverse.length+24*(ScanMachine.roll M.reverse []).2+1)
      ≤ 60*(A.length+B.length)+12 := by
    simp only [List.length_map] at bound
    rw [List.length_reverse,count]; omega
  have inputs : (M.map Cell.point).toFinset=(A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset := by
    ext p
    simpa using (perm.map Cell.point).mem_iff (a:=p)
  have keep {L : List Cell} (c : Chain m.heap 1 L) : Chain n.heap 1 L :=
    frame.chain (by decide) (by decide) (by decide) (merge.frame.chain (by decide) (by decide) (by decide) c)
  refine ⟨n,_,whole.weaken cost (by simp [MergeMachine.At,Flow.state,←same]),
    frame.1.symm.trans same.symm,keep a,keep b,stack,top,?_,?_,fun i j n5 n6 => (frame.2 i j n5).trans (merge.frame.2 i j n6),?localRows⟩
  case localRows =>
    intro i hi
    exact (elsewhere i (fun mem => hi ((perm.map Cell.addr).mem_iff.mp (by simpa using mem)))).trans (merge.outside i hi)
  · intro q h
    have before := ScanMachine.roll_subset M.reverse [] h
    exact perm.mem_iff.mp (by simpa using before)
  exact shape.trans ((Scan.build_correct ord).trans (congrArg UpperChain inputs))

theorem run_frame (A B : List Cell) (m : Memory) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (left : m.regs 0=head A) (right : m.regs 1=head B) (acc : m.regs 2=.nil) (null : m.regs 3=.nil)
    (distinct : MergeMachine.Unique (A++B))
    (ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1)) :
    ∃ n : Memory, ∃ out : List Cell,
      Trace (withCode text_) (initial m) (final_ n) (60*(A.length+B.length)+12) m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ Chain n.heap 1 A ∧ Chain n.heap 1 B ∧ Chain n.heap 5 out ∧
      n.regs 1=head out ∧ out ⊆ A++B ∧ out.map Cell.point=UpperChain ((A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset) ∧
      (∀ i j, j≠5 → j≠6 → FingerTree.Code.read n.heap i j=FingerTree.Code.read m.heap i j) := by
  obtain ⟨n,out,go,size,ca,cb,stack,cur,sub,hull,fields,_⟩ := run_local A B m a b left right acc null distinct ordA ordB
  exact ⟨n,out,go,size,ca,cb,stack,cur,sub,hull,fields⟩

theorem run (A B : List Cell) (m : Memory) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (left : m.regs 0=head A) (right : m.regs 1=head B) (acc : m.regs 2=.nil) (null : m.regs 3=.nil)
    (distinct : MergeMachine.Unique (A++B))
    (ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1)) :
    ∃ n : Memory, ∃ out : List Cell,
      Trace (withCode text_) (initial m) (final_ n) (60*(A.length+B.length)+12) m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ Chain n.heap 1 A ∧ Chain n.heap 1 B ∧ Chain n.heap 5 out ∧
      n.regs 1=head out ∧ out ⊆ A++B ∧ out.map Cell.point=UpperChain ((A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset) := by
  obtain ⟨n,out,path,keys,ca,cb,visible,top,sub,hull,_⟩ := run_frame A B m a b left right acc null distinct ordA ordB
  exact ⟨n,out,path,keys,ca,cb,visible,top,sub,hull⟩

end DCH.Merger.Physical.UnionScan
