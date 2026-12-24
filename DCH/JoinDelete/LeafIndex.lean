module

public import DCH.JoinDelete.LeafRemove
import Mathlib.Tactic

/-! Install the inverse leaf occurrence in every stable base while building
an extracted leaf. The scan preserves the leaf's two list threads. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LeafRemove
open PointerMachine Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open ExtractorMove (Local View)
open scoped Classical

abbrev Code := Script 10 9

def testEnd : Code := .branch (.equal 0 1) (set 2 0) (set 2 1)
def startIndex : Code := .seq (ops [.assignment (.clear 1),.assignment (.constant 0 3)]) testEnd
def record : Code := .seq (ops [.read 0 0 4,.write 4 6 0]) (.seq (load 0 1 0) testEnd)
def visit : Routine 10 9 := .repeatWhile (.less 3 2) 0 (record.code 0)
def index : Routine 10 9 := .seq 0 (startIndex.code 0) visit

private def Cursor (s : Local) (xs : List Cell) := s.reg 0=head xs ∧ s.reg 1=.nil ∧
  s.reg 2=.scalar (if xs.isEmpty then 0 else 1) ∧ s.reg 3=.scalar 0

private theorem test_exec (s : Local) (xs : List Cell) (ptr : s.reg 0=head xs) (null : s.reg 1=.nil) :
    testEnd.exec s=some (s.put 2 (.scalar (if xs.isEmpty then 0 else 1))) := by
  cases xs <;> simp [testEnd,Script.exec,Comparison.target,ptr,null,head,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem visit_runs (xs : List Cell) (m : Local) (port : Cursor m xs) (chain : Chain m.heap 1 xs)
    (nd : (xs.map Cell.base).Nodup) :
    ∃ n, visit.Runs m n (11*xs.length+1) m.size ∧ Preserves m.heap n.heap 6 ∧
      (∀ c∈xs, FingerTree.Code.read n.heap c.base 6=some (.ptr c.addr)) ∧
      ∀ i∉xs.map Cell.base, FingerTree.Code.read n.heap i 6=FingerTree.Code.read m.heap i 6 := by
  induction xs generalizing m with
  | nil =>
    have stop : (Comparison.less 3 2).target m=some false := by simp [Comparison.target,port.2.2.2,port.2.2.1]
    exact ⟨m,(Routine.while_done (body:=record.code 0) (reg:=0) stop).mono (by simp) le_rfl,.refl ..,by simp,by simp⟩
  | cons c xs ih =>
    obtain ⟨ptr,null,tag,zero⟩ := port
    have go : (Comparison.less 3 2).target m=some true := by norm_num [Comparison.target,tag,zero]
    obtain ⟨row,lk,base,next,⟨br,bl,_,_⟩,tail⟩ := chain
    let h := m.heap.insert c.base (Function.update br 6 (.ptr c.addr))
    let u : Local := ⟨(m.put 4 (.ptr c.base)).reg,h⟩
    let v := u.put 0 (head xs)
    let w := v.put 2 (.scalar (if xs.isEmpty then 0 else 1))
    have frame : Preserves m.heap h 6 := .edit bl ..
    obtain ⟨nr,nl,nt⟩ := fetch ((frame.2 c.addr 1 (by decide)).trans (show FingerTree.Code.read m.heap c.addr 1=some (head xs) by simp [FingerTree.Code.read,lk,next]))
    have cur : v.reg 0 = head xs := by simp [v,Store.put]
    have off := test_exec v xs cur null
    have load_ : (ops [.read 0 0 4,.write 4 6 0] : Code).exec m=some u := by
      simp [ops,Script.exec,Atom.exec,ptr,head,lk,base,bl,u,h,Store.put,Function.update]
    have readNext : (load 0 1 0 : Code).exec u=some v := by
      simp [load,Script.exec,Atom.exec,show u.reg 0=.ptr c.addr from ptr,show u.heap.lookup c.addr=some nr from nl,nt,v]
    have run : record.exec m=some w := by simp [record,Script.exec,load_,readNext,w,off]
    have wp : Cursor w xs := ⟨cur,null,by simp [w,Store.put],zero⟩
    obtain ⟨n,more,preserve,refs,away⟩ := ih w wp (frame.chain (by decide) (by decide) (by decide) tail) (List.nodup_cons.mp nd).2
    have size : w.size=m.size := congrArg Finset.card frame.1.symm
    refine ⟨n,(Routine.while_step go (record.sound 0 run).1 more).mono ?_ (by simp [size]),frame.trans preserve,?_,?_⟩
    · change 9+2+(11*xs.length+1)≤_
      simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hn
      · rw [away _ (List.nodup_cons.mp nd).1]
        simp [w,v,u,h,Store.put,FingerTree.Code.read]
      · exact refs z hn
    · intro i hi
      rw [away _ (fun he => hi (.tail _ he))]
      change FingerTree.Code.read h i 6=_
      simp [FingerTree.Code.read,h,Finmap.lookup_insert_of_ne,show i≠c.base from fun e => hi (e ▸ List.mem_cons_self)]

/-- Generate all leaf occurrence pointers in a single scan. The input hull
can be empty. Each newly installed pointer is immediately usable by the
constant-time leaf removal program. -/
theorem index_runs {d : Directory} {S : Finset Point} (m : Local) (xs : List Cell)
    (hull : JoinVisibility.HullList d m.heap S xs) (ptr : m.reg 0=head xs) :
    ∃ n, index.Runs m n (11*xs.length+9) m.size ∧ Preserves m.heap n.heap 6 ∧
      ∀ c∈xs, FingerTree.Code.read n.heap c.base 6=some (.ptr c.addr) := by
  let z := (m.put 1 .nil).put 3 (.scalar 0)
  let w := z.put 2 (.scalar (if xs.isEmpty then 0 else 1))
  have null : z.reg 1=.nil := by simp [z,Store.put,Function.update]
  have stop := test_exec z xs ptr null
  have init : startIndex.exec m=some w := by
    simp [startIndex,ops,Script.exec,Atom.exec,Assignment.eval,z,w] at stop ⊢
    exact stop
  have unique := (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [←hull.points] at unique
  have distinct : (xs.map Cell.base).Nodup := by
    simp only [List.Nodup,List.pairwise_map] at unique ⊢
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb ne eq
    exact ne (SourceSplice.base_same (SourceSplice.Chain.hasPayload hull.chain ha).2 (SourceSplice.Chain.hasPayload hull.chain hb).2 eq)
  obtain ⟨n,run,frame,refs,_⟩ := visit_runs xs w ⟨ptr,null,by simp [w,Store.put],by simp [w,z,Store.put,Function.update]⟩ hull.chain distinct
  refine ⟨n,(Routine.seq_runs 0 (startIndex.sound 0 init).1 run).mono ?_ ?_,frame,refs⟩
  · change 7+1+(11*xs.length+1)≤_
    omega
  · change max m.size m.size≤_; simp

private theorem leaf_batch {σ} {ops : Merger.Operations σ} {left right start finish points}
    (run : MoveRun (PathRun ops left right) start points finish) (leaf : ∃ ps,start.tree=.leaf ps) :
    finish.mergerUnits=start.mergerUnits+points.length ∧ finish.store⊆start.store := by
  induction run with
  | nil => exact ⟨by simp,Finset.Subset.rfl⟩
  | cons first _ ih =>
    cases first with
    | leaf A B p tm units =>
      obtain ⟨count,sub⟩ := ih ⟨_,rfl⟩
      refine ⟨?_,sub.trans ?_⟩
      · simp only [List.length_cons] at *;omega
      · change (A++B).toFinset ⊆ (A++_::B).toFinset
        intro q; simp; tauto
    | @up d c sibling m loc p tm units t L child ans replace report readout addr =>
      obtain ⟨_,impossible⟩ := leaf
      cases d <;> cases impossible

/-- A fully instantiated extractor rebuild for a threaded leaf child.
The program initializes the inverse pointers before it starts removing
points, so its inputs need only the physical hulls and the owner fields. -/
def leafExtractor : Routine 16 9 := .seq 0 ((load 12 1 0 : ExtractorMove.Code).code 0)
  (.seq 0 (index.bank 6) (ExtractorMove.rebuild program))

set_option maxRecDepth 8192 in
theorem leafExtractor_runs {σ} (ops : Merger.Operations σ) (live : Point → Bool)
    (left right : PhysicalStep σ) (d : Directory) (m : ExtractorMove.Mem) (a : TraversalState σ)
    (xs outer : List Cell) (node owner : ℕ) (X : Finset Point)
    (leaf : a.tree=.leaf (xs.map Cell.point)) (thread : SourceSplice.Thread m.heap node xs)
    (hull : JoinVisibility.HullList d m.heap a.store xs) (oldHull : JoinVisibility.HullList d m.heap (a.store∪X) outer)
    (view : View m.heap outer X owner) (apart : (outer.map Cell.addr).Disjoint (node::xs.map Cell.addr))
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store ∩ V
    ∃ (n : ExtractorMove.Mem) (b : TraversalState σ) (rest out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      leafExtractor.Runs m n (491*P.card+152) (m.size+6*P.card+3) ∧
      MoveRun (PathRun ops left right) a (extractList a.store X) b ∧ Disjoint b.store V ∧
      V ⊆ vertexFinset (b.store∪V) ∧ 2*(vertexFinset (b.store∪V)).card ≤ (vertexFinset b.store).card+3*V.card ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) n).reg,n.heap⟩ (inputsAt false b.store V) dir l r rest outer es ∧
      ∀ c∈out, FingerTree.Code.read n.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
        FingerTree.Code.read n.heap c.base 2=some (.ptr owner) := by
  let u := m.put 0 (head xs)
  have input : FingerTree.Code.read m.heap node 1=some (head xs) := by cases xs <;> exact thread.forward.1
  obtain ⟨hdr,lk,hd⟩ := fetch input
  have load_ : (load 12 1 0 : ExtractorMove.Code).exec m=some u := by simp [load,Script.exec,Atom.exec,atNode,lk,hd,u]
  obtain ⟨z,build,frame,refs⟩ := index_runs (Store.base (K:=6) u) xs hull (by simp [Store.base,u,Store.put])
  let w := z.extend (Store.extra (R:=10) (K:=6) u)
  have actual := index.bank_runs (Store.extra (R:=10) (K:=6) u) build
  rw [Store.extend_base] at actual
  have hull' : JoinVisibility.HullList d w.heap a.store xs :=
    ⟨frame.chain (by decide) (by decide) (by decide) hull.chain,hull.points,hull.handles⟩
  have oldHull' : JoinVisibility.HullList d w.heap (a.store∪X) outer :=
    ⟨frame.chain (by decide) (by decide) (by decide) view.chain,oldHull.points,oldHull.handles⟩
  have leaf' : Rep d node outer w.heap a := ⟨xs,leaf,⟨thread.forward.copy (fun _ _ => frame.2 _ 1 (by decide)),
    thread.backward.copy (fun _ _ => frame.2 _ 8 (by decide)),thread.unique,hull'.chain⟩,hull',refs,apart⟩
  have view' : View w.heap outer X owner := by
    refine ⟨oldHull'.chain,fun c hc => ?_⟩
    obtain ⟨r,rc,rl⟩ := view.owns c hc
    obtain ⟨r',rc',link⟩ := fetch ((frame.2 c.base 2 (by decide)).trans (show FingerTree.Code.read (Store.base (K:=6) u).heap c.base 2=some (r 2) by simp [u,Store.base,Store.put,FingerTree.Code.read,rc]))
    exact ⟨r',rc',link ▸ rl⟩
  obtain ⟨n,b,rest,out,dir,l,r,es,done_,run,sep,geom,ineq,root,parent,finalHull,ready,res⟩ := ExtractorMove.rebuild_runs
    (child d node owner m.size X outer oldHull.handles ops live left right) d (fun _ _ => head_at)
    w a leaf' view' actual.output_size oldHull' old visible need cur own atNode
  have walk := Routine.seq_runs 0 ((load 12 1 0 : ExtractorMove.Code).sound 0 load_).1 (Routine.seq_runs 0 actual done_)
  obtain ⟨count,sub⟩ := leaf_batch run ⟨_,leaf⟩
  have noNew : newlyVisible a.store b.store=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp bad
    apply of_decide_eq_true bad
    rw [←hull.points]
    have before := sub (upperVertices_subset _ (mem_upperChain.mp hp))
    simpa [TraversalState.store,leaf,Node.store] using before
  obtain ⟨seq_,members,len⟩ := ExtractorMove.extract_schedule oldHull.points old visible need
  have plen : (extractList a.store X).length=(vertexFinset a.store ∩ vertexFinset (a.store∪X)).card := by
    rw [←members,seq_,List.toFinset_card_of_nodup]
    exact ((upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))).filter _
  have lenC : xs.length=(vertexFinset a.store).card := by simpa [chain_length] using congrArg List.length hull.points
  have lenV : outer.length=(vertexFinset (a.store∪X)).card := by simpa [chain_length] using congrArg List.length oldHull.points
  dsimp only at done_ ⊢
  unfold needsExtraction at need
  refine ⟨n,b,rest,out,dir,l,r,es,walk.mono ?_ ?_,run,sep,geom,ineq,root,parent,finalHull,ready,res⟩
  · rw [noNew, List.length_nil, count, plen]
    change 1+1+(11*xs.length+9+1+(419*_+119*0+140+(28*(a.mergerUnits+_)-28*a.mergerUnits))) ≤ _
    omega
  · rw [noNew]
    change max m.size (max m.size (m.size+2*(3*_+0)+3)) ≤ _
    omega

end DCH.JoinDelete.Physical.LeafRemove
