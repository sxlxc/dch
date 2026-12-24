module

public import DCH.JoinDelete.ForkPath
import Mathlib.Tactic

/-! The threaded leaf is an actual callee of the bottom-up fork program.
The source splice returns its detached occurrence. The parent can climb its
unchanged upward link, including after deleting a singleton. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine Merger Merger.Physical FingerTree.Code Merger.Physical.BridgeCode
open ExtractorMove (Local Mem Code)
open scoped Classical

def leafReturn : Code := ops [.assignment (.copy 6 2),.assignment (.clear 0)]
def leaf : Routine 16 9 := .seq 0 (LeafRemove.program.bank 6) (leafReturn.code 0)

/-- At a leaf, the cleaned child packet is empty. Its old occurrence is
retained for the ancestor's continuation. All parent records outside the
leaf's mutable thread retain every field. -/
theorem leaf_descent {σ} (ops : Operations σ) (live : Point→Bool) (d : Directory)
    (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (cap : ℕ) (h : Storage)
    (pre post : List Cell) (v : Cell) (time units node slot dir : ℕ) (cache : σ) (I : Inputs) (loc : LocatorTable)
    (src : SourceSplice.Thread h node (pre++v::post))
    (points : (pre++v::post).map Cell.point=UpperChain ((pre++v::post).map Cell.point).toFinset)
    (base : v.base=d.base v.point) (inv : FingerTree.Code.read h v.base 6=some (.ptr v.addr))
    (bottom : FingerTree.Code.read h v.addr 5=some .nil)
    (above : FingerTree.Code.read h v.addr 4=some (.ptr slot))
    (handle : FingerTree.Code.read h slot 3=some (.ptr (loc.locate v.point)))
    (parent : FingerTree.Code.read h (loc.locate v.point) 8=some (.ptr dir))
    (away : loc.locate v.point∉node::(pre++v::post).map Cell.addr)
    (resident : ∀ k, (∀ i∉node::(pre++v::post).map Cell.addr,∀ f,
        FingerTree.Code.read k i f=FingerTree.Code.read h i f) → rep (unwound k slot v.addr) dir cache I loc) :
    Descent leaf (CheckedRun.atForm ops live .leaf) d live rep cap h
      ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩ v.point node v.addr slot dir cache I loc := by
  intro m heap arg root _ _ size
  subst h
  obtain ⟨n,call,removed,_,payload,field,outside⟩ := LeafRemove.remove (Store.base (K:=6) m) src
    (arg.trans (congrArg Word.ptr base.symm)) root inv
  let u := n.extend (Store.extra (R:=10) (K:=6) m)
  let z := (u.put 2 (.ptr v.addr)).put 0 .nil
  have native := LeafRemove.program.bank_runs (Store.extra (R:=10) (K:=6) m) call
  rw [Store.extend_base] at native
  have ret : leafReturn.exec u=some z := by
    simp [leafReturn,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,show u.reg 6=.ptr v.addr from removed,z]
  let A := pre.map Cell.point
  let B := post.map Cell.point
  let t : TraversalState σ := ⟨.leaf (A++B),time,units+1⟩
  have canonical : A++v.point::B=UpperChain (A++v.point::B).toFinset := by simpa [A,B] using points
  obtain ⟨shrink,_⟩ := LeafRemove.erase_geometry A B v.point live canonical
  have no_new : newlyVisible (A++v.point::B).toFinset (A++B).toFinset=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    have old := shrink.subset (upperVertices_subset _ (mem_upperChain.mp hq))
    exact (of_decide_eq_true yes) (canonical ▸ List.mem_toFinset.mp old)
  have empty : newlyVisible ((Node.leaf ((pre++v::post).map Cell.point) : Node σ).store) t.store=[] := by
    simpa [t,Node.store,TraversalState.store,A,B] using no_new
  refine ⟨z,t,(Routine.seq_runs 0 native (leafReturn.sound 0 ret).1).mono ?_ ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 28+1+4≤_;simp [clock,unitCost,t,Nat.mul_add];omega
  · exact max_le size (call.output_size.trans size)
  · simp [clock,unitCost,t,Nat.mul_add]
  · change CheckedRun ops live .leaf _ _ _ _ _ _
    change newlyVisible _ t.store=_ at empty
    rw [show newlyVisible (TraversalState.store ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩) t.store=[] from empty]
    have step := PathRun.leaf (ops:=ops) (left:=fun _ _ _ _ => False) (right:=fun _ _ _ _ => False)
      A B v.point time units
    apply CheckedRun.finish (t:=t) (u:=t) (xs:=[]) (v:=0) (d:=0) (g:=0)
    · simpa [A,B,t] using step
    · exact .nil
    · exact .keep (by simp [Form.Needs])
  · simpa [t,TraversalState.store,Node.store,A,B] using shrink
  · rw [show newlyVisible (TraversalState.store ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩) t.store=[] from empty]
    exact ⟨[],by simp [z,Store.put,head],trivial,rfl,by simp⟩
  · simp [z,Store.put,Function.update]
  · exact (field _ 4 (by decide) (by decide)).trans above
  · exact (field _ 3 (by decide) (by decide)).trans handle
  · exact (outside _ away 8).trans parent
  · have q : SourceSplice.HasPayload n.heap v := payload v (SourceSplice.Chain.hasPayload src.cells (by simp))
    have eq : (⟨v.addr,d.base v.point,v.point⟩ : Cell)=v := by cases v; simp_all
    exact ⟨eq ▸ q,(field _ 5 (by decide) (by decide)).trans bottom⟩
  · exact resident _ outside

end DCH.JoinDelete.Physical.ForkPath
