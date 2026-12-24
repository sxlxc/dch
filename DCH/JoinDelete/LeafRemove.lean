module

public import DCH.JoinDelete.ExtractorRebuild
import Mathlib.Tactic

/-! Constant-time visible deletion in a threaded Join–Delete leaf.
The caller's stable base contains the current leaf occurrence in field
six. The shell is detached while its base remains live for ancestor calls. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LeafRemove
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode
open SourceSplice (Thread HasPayload)
open ExtractorMove (Local View)
open scoped Classical

def setup : Script 10 9 := ops [.assignment (.copy 1 9),.read 0 6 0,.assignment (.clear 1)]
def splice : Routine 10 9 := ⟨_,SourceSplice.start false,SourceSplice.text_ false⟩
def program : Routine 10 9 := .seq 0 (setup.code 0) splice

/-- A leaf is its entire upper chain. Each point has an inverse pointer to
its own shell. The protecting parent owns a separate list of shell records. -/
def Rep (d : Directory) (node : ℕ) (outer : List Cell) (h : Storage) (s : TraversalState σ) :=
  ∃ xs : List Cell, s.tree=.leaf (xs.map Cell.point) ∧ Thread h node xs ∧
    JoinVisibility.HullList d h s.store xs ∧ (∀ c∈xs, FingerTree.Code.read h c.base 6=some (.ptr c.addr)) ∧
    (outer.map Cell.addr).Disjoint (node::xs.map Cell.addr)

theorem head_at {d node outer h} {s : TraversalState σ} (ok : Rep d node outer h s) :
    ∃ xs, JoinVisibility.HullList d h s.store xs ∧ FingerTree.Code.read h node 1=some (head xs) := by
  obtain ⟨xs,_,th,hull,_,_⟩ := ok
  exact ⟨xs,hull,by cases xs <;> exact th.forward.1⟩

theorem erase_geometry (A B : List Point) (p : Point) (live : Point → Bool)
    (valid : A++p::B=UpperChain (A++p::B).toFinset) :
    Removal live (A++p::B).toFinset (A++B).toFinset p ∧ A++B=UpperChain (A++B).toFinset := by
  have inc := upperChain_increasing (A++p::B).toFinset
  rw [←valid] at inc
  obtain ⟨_,post,cross⟩ := List.pairwise_append.mp inc
  have absent : p∉(A++B).toFinset := by
    intro hp
    rcases List.mem_append.mp (List.mem_toFinset.mp hp) with ha|hb
    · exact (cross p ha p List.mem_cons_self).false
    · exact ((List.pairwise_cons.mp post).1 p hb).false
  have shr : Removal live (A++p::B).toFinset (A++B).toFinset p := by
    refine ⟨?_,absent,?_⟩ <;> intro q <;> simp <;> tauto
  have noNew : newlyVisible (A++p::B).toFinset (A++B).toFinset=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have old : q∈UpperChain (A++p::B).toFinset := valid ▸ List.mem_toFinset.mp
      (shr.subset (upperVertices_subset _ (mem_upperChain.mp hq)))
    exact fun yes => (of_decide_eq_true yes) old
  have eq := shr.splice valid.symm
  rw [noNew] at eq
  exact ⟨shr,by simpa only [List.append_nil,List.nil_append] using eq.symm⟩

theorem remove_framed (m : Local) {node : ℕ} {pre post : List Cell} {v : Cell}
    (th : Thread m.heap node (pre++v::post)) (p : m.reg 0=.ptr v.base) (root : m.reg 1=.ptr node)
    (loc : FingerTree.Code.read m.heap v.base 6=some (.ptr v.addr)) :
    ∃ n, program.Runs m n 28 m.size ∧ n.reg 6=.ptr v.addr ∧ Thread n.heap node (pre++post) ∧
      (∀ c, HasPayload m.heap c → HasPayload n.heap c) ∧
      (∀ i f, f≠1 → f≠8 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      (∀ i, i∉node::(pre++v::post).map Cell.addr → ∀ f, FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧ n.heap.keys=m.heap.keys := by
  obtain ⟨row,lk,inv⟩ := fetch loc
  let z := ((m.put 9 (.ptr node)).put 0 (.ptr v.addr)).put 1 .nil
  have start : setup.exec m=some z := by simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,p,root,lk,inv,z]
  let mem : Memory := ⟨z.reg,z.heap⟩
  let prev := SourceSplice.lastAddr pre
  let after := SourceSplice.headAddr post
  have prevMem : ∀ i∈prev,i∈(pre++v::post).map Cell.addr := by
    intro i hi; rw [List.map_append]; exact List.mem_append_left _ (SourceSplice.lastAddr_mem hi)
  have afterMem : ∀ i∈after,i∈(pre++v::post).map Cell.addr := by
    intro i hi; rw [List.map_append,List.map_cons]; exact List.mem_append_right _ (.tail _ (SourceSplice.headAddr_mem hi))
  have left := SourceSplice.maybeLive th prevMem
  have right := SourceSplice.maybeLive th afterMem
  obtain ⟨n,go,effect⟩ := SourceSplice.run false mem node v.addr prev after []
    (by simp [mem,z,Store.put,Function.update]) (by simp [mem,z,Store.put,head])
    (by simp [mem,z,Store.put,Function.update]) th.neighbors.1 th.neighbors.2 trivial left right
  have stop : splice.code (SourceSplice.final_ false)=.halt := by
    rw [show splice.code _ = SourceSplice.text_ false (SourceSplice.final_ false) from rfl,
      SourceSplice.text_,SourceSplice.final_,Link.right_code,
      show Flow.instruction SourceSplice.blocks (Flow.entry SourceSplice.blocks 9)=.halt from
        Flow.halt SourceSplice.blocks (b:=9) rfl rfl n]; rfl
  let last : Local := ⟨n.regs,n.heap⟩
  have part : splice.Runs z last 21 z.size := ⟨_,stop,go⟩
  refine ⟨last,(Routine.seq_runs 0 (setup.sound 0 start).1 part).mono (by decide) (by simp [z,Store.size,Store.put]),effect.removed,
    by simpa using th.replace (fresh:=[]) trivial (by simp) effect,effect.payload th (by trivial),?_,?_,effect.keys⟩
  · intro i f a b
    exact SharedHandle.splice_fields effect i f ⟨a,b⟩ (.inl (by simp))
  · intro i away f
    obtain ⟨h,frame,_,heap⟩ := effect.written
    have ne : i≠prev.getD node := by
      cases eq : prev with
      | none => exact fun e => away (e ▸ List.mem_cons_self)
      | some j => exact fun e => away (.tail _ (e ▸ prevMem j eq))
    have nr : i≠after.getD node := by
      cases eq : after with
      | none => exact fun e => away (e ▸ List.mem_cons_self)
      | some j => exact fun e => away (.tail _ (e ▸ afterMem j eq))
    change FingerTree.Code.read n.heap i f=_
    rw [heap,SourceSplice.linked_read node prev after [] (frame.keys ▸ left) (frame.keys ▸ right) (by simp [SourceSplice.lastAddr])]
    simpa [ne,nr,SourceSplice.lastAddr,mem,z,Store.put] using frame.field i f (.inl (by simp))

theorem remove (m : Local) {node : ℕ} {pre post : List Cell} {v : Cell}
    (th : Thread m.heap node (pre++v::post)) (p : m.reg 0=.ptr v.base) (root : m.reg 1=.ptr node)
    (loc : FingerTree.Code.read m.heap v.base 6=some (.ptr v.addr)) :
    ∃ n, program.Runs m n 28 m.size ∧ n.reg 6=.ptr v.addr ∧ Thread n.heap node (pre++post) ∧
      (∀ c, HasPayload m.heap c → HasPayload n.heap c) ∧
      (∀ i f, f≠1 → f≠8 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      ∀ i, i∉node::(pre++v::post).map Cell.addr → ∀ f, FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨n,go,ret,rest,own,fields,frame,_⟩ := remove_framed m th p root loc
  exact ⟨n,go,ret,rest,own,fields,frame⟩

/-- The physical leaf discharges the extractor's entire child-call contract.
No merger replacement assumption is needed in a leaf. -/
theorem child (d : Directory) (node owner cap : ℕ) (X : Finset Point) (outer : List Cell)
    (bases : ∀ c∈outer,c.base=d.base c.point) (ops : Operations σ) (live : Point → Bool)
    (left right : PhysicalStep σ) :
    ExtractorMove.Child program (PathRun ops left right) (Rep d node outer) live
      (fun s => 28*s.mergerUnits) cap node owner X outer := by
  intro m a c hc rep view size vis arg root
  obtain ⟨xs,shape,th,hull,locator,apart⟩ := rep
  have tree : c.point∈(xs.map Cell.point).toFinset := by
    have mem := upperVertices_subset _ (mem_vertexFinset.mp vis)
    simpa [TraversalState.store,shape,Node.store] using mem
  obtain ⟨v,hv,pt⟩ := List.mem_map.mp (List.mem_toFinset.mp tree)
  have base := (bases c hc).trans ((congrArg d.base pt).symm.trans (hull.handles v hv).symm)
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hv
  subst xs
  obtain ⟨n,run,_,keep,pay,field,away⟩ := remove m th (arg.trans (congrArg Word.ptr base)) root (locator v (by simp))
  let b : TraversalState σ := ⟨.leaf ((pre++post).map Cell.point),a.mergerTime,a.mergerUnits+1⟩
  have old : (pre.map Cell.point ++ v.point :: post.map Cell.point)=UpperChain ((pre.map Cell.point)++v.point::post.map Cell.point).toFinset := by
    simpa [TraversalState.store,shape,Node.store] using hull.points
  obtain ⟨del,order⟩ := erase_geometry _ _ _ live old
  have inc (z : Cell) (hz : z∈pre++post) : z∈pre++v::post := by simp only [List.mem_append,List.mem_cons] at *; tauto
  have after_ : Rep d node outer n.heap b := by
    refine ⟨pre++post,rfl,keep,⟨keep.cells,by simpa [b,TraversalState.store,Node.store] using order,fun z hz => hull.handles z (inc z hz)⟩,
      fun z hz => (field _ 6 (by decide) (by decide)).trans (locator z (inc _ hz)),?_⟩
    intro i ho hj
    apply apart ho
    simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons] at hj ⊢
    tauto
  have view' : View n.heap outer X owner := by
    have chain := SourceSplice.build_chain outer (((SourceSplice.chain_fields view.chain).copy (fun i hi => away i
      (fun h => apart hi h) 1))) (fun q h => pay q (SourceSplice.Chain.hasPayload view.chain h))
    refine ⟨chain,fun q h => ?_⟩
    obtain ⟨r,lk,owner_⟩ := view.owns q h
    obtain ⟨z,zr,w⟩ := fetch ((field q.base 2 (by decide) (by decide)).trans
      (show FingerTree.Code.read m.heap q.base 2=some (r 2) by simp [FingerTree.Code.read,lk]))
    exact ⟨z,zr,w ▸ owner_⟩
  refine ⟨n,b,[],run.mono (by simp [b,Nat.mul_add]) size,(by simp [b,Nat.mul_add]),after_,view',?_,?_⟩
  · cases a with | mk t time units =>
      dsimp only at shape
      subst t
      simpa [b,List.map_append,pt] using
        (PathRun.leaf (ops:=ops) (left:=left) (right:=right) (pre.map Cell.point) (post.map Cell.point) v.point time units)
  · simpa [TraversalState.store,b,shape,Node.store,pt] using del

end DCH.JoinDelete.Physical.LeafRemove
