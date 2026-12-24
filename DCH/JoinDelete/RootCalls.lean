module

public import DCH.JoinDelete.RootDelete
public import DCH.JoinDelete.ForkLeaf
import Mathlib.Tactic

/-! Concrete checked entries for the public root dispatcher. A root leaf
does not need an ancestor continuation; the ordinary fork runs the
smaller checked children and same-level tombstone cleanup. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.RootDelete
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem)
open scoped Classical

theorem leaf_call {σ} (ops : Operations σ) (live : Point→Bool) (d : Directory)
    (h : Storage) (pre post : List Cell) (v : Cell) (time units node cap : ℕ)
    (th : Thread h node (pre++v::post))
    (points : (pre++v::post).map Cell.point=UpperChain ((pre++v::post).map Cell.point).toFinset)
    (base : v.base=d.base v.point) (inv : FingerTree.Code.read h v.base 6=some (.ptr v.addr))
    (bottom : FingerTree.Code.read h v.addr 5=some .nil) :
    RootCall leaf ops .leaf live d ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩ v.point h node v.addr cap := by
  intro m heap size arg root _
  subst h
  obtain ⟨k,call,ret,_,payload,field,_⟩ := LeafRemove.remove (Store.base (K:=6) m) th
    (arg.trans (congrArg Word.ptr base.symm)) root inv
  let u := k.extend (Store.extra (R:=10) (K:=6) m)
  let n := (u.put 2 (.ptr v.addr)).put 0 .nil
  have linked := LeafRemove.program.bank_runs (Store.extra (R:=10) (K:=6) m) call
  rw [Store.extend_base] at linked
  have end_ : leafReturn.exec u=some n := by
    simp [leafReturn,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,show u.reg 6=.ptr v.addr from ret,n]
  let A := pre.map Cell.point
  let B := post.map Cell.point
  let a : TraversalState σ := ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩
  let t : TraversalState σ := ⟨.leaf (A++B),time,units+1⟩
  have ordered : A++v.point::B=UpperChain (A++v.point::B).toFinset := by simpa [A,B] using points
  obtain ⟨shr,_⟩ := LeafRemove.erase_geometry A B v.point (markBit live v.point) ordered
  have gone : newlyVisible (A++v.point::B).toFinset (A++B).toFinset=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    exact (of_decide_eq_true yes) (ordered ▸ List.mem_toFinset.mp (shr.subset (upperVertices_subset _ (mem_upperChain.mp hq))))
  have empty : newlyVisible a.store t.store=[] := by simpa [a,t,TraversalState.store,Node.store,A,B] using gone
  have detached : Detached d n.heap v.point v.addr := by
    refine ⟨?_,(field _ 5 (by decide) (by decide)).trans bottom⟩
    rw [←base];exact payload v (SourceSplice.Chain.hasPayload th.cells (by simp))
  refine ⟨n,t,(Routine.seq_runs 0 linked (leafReturn.sound 0 end_).1).mono ?_ ?_,?_,?_,?_,?_,by simp [n,Store.put,Function.update],detached,trivial⟩
  · change 28+1+4≤_;simp [clock,unitCost,t,Nat.mul_add];omega
  · exact max_le size (call.output_size.trans size)
  · change CheckedRun _ _ .leaf _ _ a v.point t _
    rw [empty]
    apply CheckedRun.finish (t:=t) (u:=t) (xs:=[]) (v:=0) (d:=0) (g:=0)
    · simpa [a,t,A,B] using PathRun.leaf (ops:=ops) (left:=fun _ _ _ _ => False) (right:=fun _ _ _ _ => False) A B v.point time units
    · exact .nil
    · exact .keep (by simp [Form.Needs])
  · simpa [t,TraversalState.store,Node.store,A,B] using shr
  · change ∀ q∈newlyVisible a.store t.store,_;simp [empty]
  · change Packet d n.heap (newlyVisible a.store t.store) _;rw [empty]
    exact ⟨[],by simp [n,Store.put,head],trivial,rfl,by simp⟩

theorem ordinary_call {σ Q M} {ops : Operations σ} {d live rep cap}
    (native : Replace M ops d rep cap) (l r : Form)
    (h : Storage) (side : Bool) (c sibling : Node σ) (time units : ℕ) (cache : σ) (loc : LocatorTable)
    (v : Cell) (node childNode below dir : ℕ) (pre post : List Cell) (tag : Word) (forest : Storage→TraversalState σ→Prop)
    (entry : ∀ m : Mem, m.heap=h → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node → m.reg 2=.ptr v.addr → m.size≤cap →
      Site Q (CheckedRun.atForm ops (markBit live v.point) l) (CheckedRun.atForm ops (markBit live v.point) r)
        d (markBit live v.point) rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (reopen : ∀ b k, Replaced rep d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ k z b, Extends k z → forest k b → forest z b)
    (opened : OpenSites Q (CheckedRun.atForm ops (markBit live v.point) l) (CheckedRun.atForm ops (markBit live v.point) r)
      d (markBit live v.point) rep forest cap node pre post v)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap) :
    RootCall (checked Q M (resume Q M)) ops (.branch false l r) live d
      ⟨forkAt side c sibling cache loc,time,units⟩ v.point h node v.addr cap := by
  intro m heap size arg root slot
  obtain ⟨n,b,go,_,step,shr,alive,packet,pivot,_,detached⟩ := checked_with_space native (entry m heap arg root slot size)
    forest reopen extend_ (resume_raw native opened) l r (fun _ => cap) room
  exact ⟨n,b,go.mono le_rfl (max_le le_rfl le_rfl),step,shr,alive,packet,pivot,detached,trivial⟩

end DCH.JoinDelete.Physical.RootDelete
