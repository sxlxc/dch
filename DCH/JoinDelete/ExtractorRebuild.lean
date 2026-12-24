module

public import DCH.JoinDelete.ExtractorMove
import Mathlib.Tactic

/-! A single CheckExtractor rebuild program. It runs the recursive move
batch, reads the surviving child's hull head, constructs the new parent
merger, and assigns every vertex of the old parent hull to the extractor. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorMove
open PointerMachine Merger.Physical Merger.Physical.BridgeCode FingerTree.Code Finset
open SourceSplice (Thread Links)
open scoped Classical

/-- Plug the existing ten-register merger creation bytecode into the
sixteen-register extractor controller. -/
def create : Routine 10 9 := ⟨_,MergerOutput.start,MergerOutput.code⟩
def inputs : Code := ops [.read 12 1 0,.assignment (.copy 15 1)]
def remember : Code := assign (.copy 0 15)
def publish : Code := ops [.assignment (.copy 15 0),.read 0 3 1,.read 1 8 9]
def recreate : Routine 16 9 := .seq 0 (inputs.code 0) (.seq 0 (create.bank 6)
  (.seq 0 (remember.code 0) (.seq 0 adopt (publish.code 0))))
def rebuildFull (Q : Routine 16 9) : Routine 16 9 := .seq 0 (programFull Q) recreate
def rebuild (Q : Routine 10 9) := rebuildFull (Q.bank 6)

private theorem thread_frame {h k : Storage} {header xs} (f : Preserves h k 2) (th : Thread h header xs) :
    Thread k header xs := ⟨th.forward.copy (fun _ _ => f.2 _ 1 (by decide)),
      th.backward.copy (fun _ _ => f.2 _ 8 (by decide)),th.unique,f.chain (by decide) (by decide) (by decide) th.cells⟩

/-- Reassigning caller-base owners preserves the new merger's directory,
source links, per-source backlinks, and union handles. -/
private theorem ready_adopt {m : Memory} {I dir l r A B es}
    (ok : SharedHandle.Creation.Ready m I dir l r A B es) {h k : Storage} (ext : Extends m.heap h)
    (frame : Preserves h k 2) {owner : ℕ} {out : List Cell} (out_ : Chain h 1 out)
    (changed : ∀ i, FingerTree.Code.read k i 2=if i∈out.map Cell.base then some (.ptr owner) else FingerTree.Code.read h i 2)
    (regs : Registers) (root : regs 9=.ptr dir) : SharedHandle.Creation.Ready ⟨regs,k⟩ I dir l r A B es := by
  have read_ {i j w} (before : FingerTree.Code.read m.heap i j=some w) (safe : j≠2 ∨ i∉out.map Cell.base) :
      FingerTree.Code.read k i j=some w := by
    obtain ne|away := safe
    · exact (frame.2 _ _ ne).trans (SourceSplice.Extends.read ext before)
    · by_cases eq : j=2
      · subst j; simpa [changed i,away] using SourceSplice.Extends.read ext before
      · exact (frame.2 _ _ eq).trans (SourceSplice.Extends.read ext before)
  have noHeader {z ys} (s : Thread h z ys) : z∉out.map Cell.base := by
    intro mem; obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
    exact SourceSplice.base_not_header (SourceSplice.Chain.hasPayload out_ hc).2 s eq
  have noAlias {z a} (ptr : FingerTree.Code.read m.heap z 0=some (.ptr a)) : z∉out.map Cell.base := by
    intro mem; obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
    obtain ⟨row,lk,x,_⟩ := (SourceSplice.Chain.hasPayload out_ hc).2
    have before := SourceSplice.Extends.read ext ptr
    rw [←eq] at before
    simp [FingerTree.Code.read,lk,x] at before
  have left := ok.roots.leftSource.extend ext
  have right := ok.roots.rightSource.extend ext
  refine ⟨ok.legal,⟨root,read_ ok.roots.leftHeader (.inl (by decide)),read_ ok.roots.rightHeader (.inl (by decide)),
    thread_frame frame left,thread_frame frame right⟩,⟨fun d => read_ (ok.directory.header d) (.inl (by cases d <;> decide)),
    fun d => read_ (ok.directory.parent d) (.inr (by cases d <;> first | exact noHeader left | exact noHeader right))⟩,
    ok.left,ok.right,ok.shells,ok.handles,ok.points,ok.side,?_,ok.reserved,ok.separate,ok.privateHeaders⟩
  intro e he
  obtain ⟨⟨a,f⟩,back,parent,mark⟩ := ok.refs e he
  refine ⟨⟨a,⟨⟨read_ f.primary (.inl (by decide)),fun d => read_ (f.shell d) (.inl (by cases d <;> decide))⟩,
    f.owned,?_⟩⟩,fun d c hc => read_ (back d c hc) (.inr (noAlias (f.rows d c hc).2.1)),
    read_ parent (.inl (by decide)),read_ mark (.inr (noAlias f.primary))⟩
  intro d c hc
  obtain ⟨pt,src,⟨row,lk,x,y⟩⟩ := f.rows d c hc
  have rx := read_ (show FingerTree.Code.read m.heap c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,lk,x]) (.inl (by decide))
  have ry := read_ (show FingerTree.Code.read m.heap c.base 1=some (.scalar c.point.2) by simp [FingerTree.Code.read,lk,y]) (.inl (by decide))
  obtain ⟨outRow,ox,ex⟩ := fetch rx
  exact ⟨pt,read_ src (.inl (by decide)),outRow,ox,ex,by simpa [FingerTree.Code.read,ox] using ry⟩

set_option maxRecDepth 8192 in
/-- The child supplies its current hull through its own header after the
batch. Only a single visible removal is assumed of the callee. The scan,
the real creation routine and the shared-base owner changes run as one
pointer program. -/
theorem rebuildFull_runs {Q : Routine 16 9} {step : PhysicalStep σ} {rep live spent extra cap node owner X outer}
    (child : FullChild Q step rep live spent extra cap node owner X outer)
    (d : Directory) (results : ∀ h b, rep h b → ∃ xs, JoinVisibility.HullList d h b.store xs ∧
      FingerTree.Code.read h node 1=some (head xs))
    (m : Mem) (a : TraversalState σ) (state : rep m.heap a) (view : View m.heap outer X owner) (size : m.size≤cap)
    (oldHull : JoinVisibility.HullList d m.heap (a.store∪X) outer)
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store ∩ V
    ∃ (n : Mem) (b : TraversalState σ) (left out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      (rebuildFull Q).Runs m n ((419+2*extra)*P.card+119*(newlyVisible a.store b.store).length+140+(spent b-spent a))
        (cap+2*(3*P.card+(newlyVisible a.store b.store).length)+3) ∧
      MoveRun step a (extractList a.store X) b ∧ Disjoint b.store V ∧
      V ⊆ vertexFinset (b.store∪V) ∧ 2*(vertexFinset (b.store∪V)).card ≤ (vertexFinset b.store).card+3*V.card ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) n).reg,n.heap⟩ (inputsAt false b.store V) dir l r left outer es ∧
      ∀ c∈out, FingerTree.Code.read n.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
        FingerTree.Code.read n.heap c.base 2=some (.ptr owner) := by
  obtain ⟨z,b,move,_,sz,st,vz,oz,nz,null,hz,moves,sub,excluded⟩ :=
    programFull_runs child m a state view size oldHull.points old visible need cur own atNode
  obtain ⟨left,lhs,src⟩ := results z.heap b st
  obtain ⟨hdr,rd,link⟩ := fetch src
  let u := (z.put 0 (head left)).put 1 (head outer)
  have input : inputs.exec z=some u := by simp [inputs,ops,Script.exec,Atom.exec,Assignment.eval,nz,rd,link,hz,u,Store.put,Function.update]
  let start : Memory := ⟨(Store.base (K:=6) u).reg,u.heap⟩
  obtain ⟨sep,extract,density,final_,ready,out,dir,l,r,es,call,clock,space,valid,ext,hd,ret,loc⟩ :=
    recreate_after_move start d a.store X b.store old visible need sub excluded left outer lhs
      ⟨vz.chain,oldHull.points,oldHull.handles⟩ (by simp [start,u,Store.base,Store.put,Function.update])
      (by simp [start,u,Store.base,Store.put])
  let end_ : Local := ⟨final_.regs,final_.heap⟩
  have native : create.Runs (Store.base (K:=6) u) end_ call.time call.space :=
    ⟨MergerOutput.finish,call.halted,Merger.Physical.Branch.trace_call call⟩
  let post := end_.extend (Store.extra (R:=10) (K:=6) u)
  have made := create.bank_runs (Store.extra (R:=10) (K:=6) u) native
  rw [Store.extend_base] at made
  let save := post.put 15 (head out)
  have postHead : post.reg 0=head out := hd
  have keep : remember.exec post=some save := by simp [remember,assign,Script.exec,Atom.exec,Assignment.eval,postHead,save]
  obtain ⟨w,adopted,wh,_,frame,changed⟩ := adopt_runs out save owner node ret.chain (by simp [save,Store.put]) oz nz null
  have tail : JoinVisibility.HullList d w.heap (a.store∪X) out :=
    ⟨frame.chain (by decide) (by decide) (by decide) ret.chain,ret.points,ret.handles⟩
  have outputs (c : Cell) (hc : c∈out) : FingerTree.Code.read w.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
      FingerTree.Code.read w.heap c.base 2=some (.ptr owner) :=
    ⟨(frame.2 _ _ (by decide)).trans (loc c hc),by simp [changed,List.mem_map_of_mem (f:=Cell.base) hc]⟩
  have nonempty : out≠[] := by
    intro empty
    have count := congrArg List.length ret.points
    simp [empty,chain_length] at count
    unfold needsExtraction at need
    omega
  obtain ⟨c,cs,eq⟩ := List.exists_cons_of_ne_nil nonempty
  have mem : c∈out := eq ▸ List.mem_cons_self
  let addr := SharedHandle.Alignment.locate es c.point
  have hit := valid.find (d:=true) (p:=c.point) (by
    change c.point∈UpperChain (vertexFinset (a.store∪X))
    rw [upperChain_vertices]; exact ret.points ▸ List.mem_map_of_mem mem)
  obtain ⟨v,hv,pt⟩ := hit
  obtain ⟨e,entry,_,wherePoint,where_⟩ := valid.members hv
  have parent : FingerTree.Code.read ready.heap addr 8=some (.ptr dir) := by
    change FingerTree.Code.read ready.heap (SharedHandle.Alignment.locate es c.point) 8=_
    rw [←pt,where_]
    exact (valid.refs e entry).2.2.1
  obtain ⟨orow,ol,field⟩ := fetch (outputs c mem).1
  obtain ⟨par,pr,pdir⟩ := fetch ((frame.2 _ 8 (by decide)).trans (SourceSplice.Extends.read ext parent))
  let n := ((w.put 0 (head out)).put 1 (.ptr addr)).put 9 (.ptr dir)
  have finalRun : publish.exec w=some n := by
    simp [publish,ops,Script.exec,Atom.exec,Assignment.eval,wh,eq,head,ol,field,addr,pr,pdir,n,Store.put,Function.update]
  have done_ := Routine.seq_runs 0 move (Routine.seq_runs 0 (inputs.sound 0 input).1 (Routine.seq_runs 0 made
    (Routine.seq_runs 0 (remember.sound 0 keep).1 (Routine.seq_runs 0 adopted (publish.sound 0 finalRun).1))))
  have headSize : post.size ≤ call.space := made.output_size
  have adoptSize : w.size≤save.size := adopted.output_size
  have len := (extract_schedule oldHull.points old visible need).2.2
  have shape : out.length=outer.length := by simpa using congrArg List.length (ret.points.trans oldHull.points.symm)
  refine ⟨n,b,left,out,dir,l,r,es,done_.mono ?_ ?_,moves,sep,extract,density,by simp [n,Store.put,Function.update],
    by simp [n,Store.put],tail,ready_adopt valid ext frame ret.chain changed _ (by simp [n,Store.base,Store.put]),outputs⟩
  · change (40+2*extra)*_+9+(spent b-spent a)+1+(4+1+(call.time+1+(1+1+(11*out.length+6+1+6))))≤_
    simp only [Nat.add_mul] at *
    omega
  · change max cap (max z.size (max call.space (max post.size (max post.size w.size)))) ≤ _
    change w.size≤post.size at adoptSize
    change call.space≤z.size+2*(3*_+_)+3 at space
    omega

theorem rebuild_runs {Q : Routine 10 9} {step : PhysicalStep σ} {rep live spent cap node owner X outer}
    (child : Child Q step rep live spent cap node owner X outer)
    (d : Directory) (results : ∀ h b, rep h b → ∃ xs, JoinVisibility.HullList d h b.store xs ∧
      FingerTree.Code.read h node 1=some (head xs))
    (m : Mem) (a : TraversalState σ) (state : rep m.heap a) (view : View m.heap outer X owner) (size : m.size≤cap)
    (oldHull : JoinVisibility.HullList d m.heap (a.store∪X) outer)
    (old : Disjoint a.store X) (visible : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X)
    (cur : m.reg 10=head outer) (own : m.reg 11=.ptr owner) (atNode : m.reg 12=.ptr node) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store ∩ V
    ∃ (n : Mem) (b : TraversalState σ) (left out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      (rebuild Q).Runs m n (419*P.card+119*(newlyVisible a.store b.store).length+140+(spent b-spent a))
        (cap+2*(3*P.card+(newlyVisible a.store b.store).length)+3) ∧
      MoveRun step a (extractList a.store X) b ∧ Disjoint b.store V ∧
      V ⊆ vertexFinset (b.store∪V) ∧ 2*(vertexFinset (b.store∪V)).card ≤ (vertexFinset b.store).card+3*V.card ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) n).reg,n.heap⟩ (inputsAt false b.store V) dir l r left outer es ∧
      ∀ c∈out, FingerTree.Code.read n.heap c.addr 3=some (.ptr (SharedHandle.Alignment.locate es c.point)) ∧
        FingerTree.Code.read n.heap c.base 2=some (.ptr owner) := by
  simpa [rebuild] using rebuildFull_runs child.full d results m a state view size oldHull old visible need cur own atNode

end DCH.JoinDelete.Physical.ExtractorMove
