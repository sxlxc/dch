module

public import DCH.Merger.Machine.ClippedEdgeEmit
import Mathlib.Tactic

/-! Run the edge kernel on the actual linked splice window. The cursor
stops at the first cell beyond the right guard. The final endpoint is
paired with itself, matching the paper-level marked-edge array. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def windowTest : Code := .branch (.equal 154 158) (set 159 0) (set 159 1)
def nextOf (q : Cell) (qs : List Cell) := qs.head?.getD q
def windowAt (qs : List Cell) (stop : Word) := nextAt (qs.map Cell.addr) stop

def edgeArgs : Code := .seq (load 154 1 157) <|
  .branch (.equal 157 158) (assign (.copy 154 155)) (assign (.copy 157 155))
def nextEdge : Code := .seq (assign (.copy 157 154)) windowTest
def windowStep (side : Bool) : Routine R F :=
  .seq 5 (edgeArgs.code 5) (.seq 5 (emitEdge side) (nextEdge.code 5))
def windowLoop (side : Bool) : Routine R F := .repeatWhile (.less 19 159) 5 (windowStep side)
def perEdge (side : Bool) := edgeArgs.cost+1+emitCost side+1+nextEdge.cost+2

theorem test_window (s : Mem) :
    windowTest.exec s=some (s.put 159 (.scalar (if s.reg 154=s.reg 158 then 0 else 1))) := by
  by_cases e : s.reg 154=s.reg 158 <;> simp [windowTest,Script.exec,Comparison.target,e,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem edge_args (s : Mem) (q : Cell) (qs : List Cell) (stop : Word)
    (ptr : s.reg 154=.ptr q.addr) (end_ : s.reg 158=stop) (link : read s.heap q.addr 1=some (windowAt qs stop))
    (apart : ∀a∈qs,Word.ptr a.addr≠stop) :
    ∃t,edgeArgs.exec s=some t ∧ t.heap=s.heap ∧ t.reg 155=.ptr (nextOf q qs).addr ∧ t.reg 157=windowAt qs stop ∧
      ∀j : Reg,j≠155 → j≠157 → t.reg j=s.reg j := by
  let u := s.put 157 (windowAt qs stop)
  let t := u.put 155 (.ptr (nextOf q qs).addr)
  have rd : (load 154 1 157 : Code).exec s=some u := read_exec ptr link
  refine ⟨t,?_,rfl,rfl,rfl,fun j a b => (Function.update_of_ne a ..).trans (Function.update_of_ne b ..)⟩
  have same : u.reg 158=stop := end_
  have current : u.reg 154=.ptr q.addr := ptr
  have nxt : u.reg 157=windowAt qs stop := rfl
  simp only [edgeArgs,Script.exec,rd,Option.bind_some,Comparison.target,nxt,same]
  cases qs with
  | nil => simp [windowAt,nextAt,nextOf,assign,Script.exec,Atom.exec,Assignment.eval,current,t]
  | cons b bs =>
    have ne := apart b List.mem_cons_self
    simp [windowAt,nextAt,nextOf,ne,assign,Script.exec,Atom.exec,Assignment.eval,nxt,t]

theorem Grows.links {h k f ids stop} (g : Grows h k) (path : Links h f ids stop) : Links k f ids stop := by
  induction ids with
  | nil => trivial
  | cons i ids ih => exact ⟨g.read path.1,ih path.2⟩

def windowSamples (mark : Cell→MarkedVertex) (xs : List Cell) := allCutSamples (xs.map mark)

private theorem samples_cons (mark : Cell→MarkedVertex) (q : Cell) (qs : List Cell) :
    windowSamples mark (q::qs)=cutSamples (mark q,mark (nextOf q qs))++windowSamples mark qs := by
  cases qs <;> rfl

/-- The end marker is a live source successor or null. The work counts a
pointer advance and loop guard in addition to each numerical edge kernel;
the exact total number of sample allocations is the array length. -/
theorem window_loop (s : Mem) {ps base} (stack : SampleStack s ps base) (side : Bool) (addr : Shortcut→ℕ) (mark : Cell→MarkedVertex)
    (qs : List Cell) (stop : Word) (path : Links s.heap 1 (qs.map Cell.addr) stop)
    (ends : ∀q∈qs,Nonempty (EdgeEnd s.heap side q (mark q) addr))
    (eqs : ∀q∈qs,∀k∈(mark q).owner,Equation s.heap addr k) (apart : ∀a∈qs,Word.ptr a.addr≠stop)
    (at_ : s.reg 154=windowAt qs stop) (end_ : s.reg 158=stop) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 159=.scalar (if s.reg 154=s.reg 158 then 0 else 1)) :
    let out := windowSamples mark qs
    ∃t,(windowLoop side).Runs s t (perEdge side*qs.length+1) (s.size+out.length) ∧ t.size=s.size+out.length ∧
      Nonempty (SampleStack t (out.reverse++ps) base) ∧ Grows s.heap t.heap ∧
      ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  induction qs generalizing s ps with
  | nil =>
    have eq : s.reg 154=s.reg 158 := at_.trans end_.symm
    have done_ : (Comparison.less 19 159).target s=some false := by norm_num [Comparison.target,zero,flag,eq]
    exact ⟨s,by simpa [windowLoop,windowSamples,allCutSamples,markedEdges] using Routine.while_done (body:=windowStep side) (reg:=5) done_,
      by rfl,by simpa [windowSamples,allCutSamples,markedEdges] using (Nonempty.intro stack),.refl _,fun _ _ => rfl⟩
  | cons q qs ih =>
    have inside : nextOf q qs∈q::qs := by cases qs <;> simp [nextOf]
    have current : s.reg 154=.ptr q.addr := at_
    have ne : s.reg 154≠s.reg 158 := (current ▸ end_ ▸ apart q List.mem_cons_self)
    have on : (Comparison.less 19 159).target s=some true := by norm_num [Comparison.target,zero,flag,ne]
    obtain ⟨u,args,heap,pb,following,saved⟩ := edge_args s q qs stop current end_ path.1 (fun a m => apart a (.tail _ m))
    have live (i : Reg) (a : i≠155) (b : i≠157) := saved i a b
    have start : SampleStack u ps base := ⟨stack.rows,stack.values,(live 156 (by decide) (by decide)).trans stack.top,heap ▸ stack.stored,stack.distinct,heap ▸ stack.baseLive,stack.private_⟩
    obtain ⟨a⟩ := ends q List.mem_cons_self
    obtain ⟨b⟩ := ends (nextOf q qs) inside
    obtain ⟨v,emit,size,⟨block⟩,growth,kept⟩ := emit_edge u start (heap ▸ a) (heap ▸ b)
      ((live 154 (by decide) (by decide)).trans current) pb ((live 5 (by decide) (by decide)).trans nil_)
      ((live 19 (by decide) (by decide)).trans zero) (fun k hit => heap ▸ hit.elim (eqs q List.mem_cons_self k) (eqs (nextOf q qs) inside k))
    have g : Grows s.heap v.heap := heap ▸ growth
    let w := v.put 154 (windowAt qs stop)
    let t := w.put 159 (.scalar (if w.reg 154=w.reg 158 then 0 else 1))
    have nxt_ : v.reg 157=windowAt qs stop := (kept 157 (by decide) (by decide)).trans following
    have adv : (assign (.copy 157 154) : Code).exec v=some w := by
      change some (v.put 154 (v.reg 157))=some w
      rw [nxt_]
    have test : nextEdge.exec v=some t := by simp only [nextEdge,Script.exec,adv,Option.bind_some,test_window,t]
    have after (j : Reg) (low : j.val<150) : t.reg j=s.reg j := by
      have off (i : Fin 192) (high : 150 ≤ i.val) : j≠i := fun eq => (low.trans_le high).ne (congrArg Fin.val eq)
      have clear : j∉([150,151,152,153,156] : List Reg) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨off _ (by decide),off _ (by decide),off _ (by decide),off _ (by decide),off _ (by decide)⟩
      exact (Function.update_of_ne (off 159 (by decide)) ..).trans ((Function.update_of_ne (off 154 (by decide)) ..).trans
        ((kept j (by omega) clear).trans (live j (off _ (by decide)) (off _ (by decide)))))
    have middle : SampleStack t ((cutSamples (mark q,mark (nextOf q qs))).reverse++ps) base :=
      ⟨block.rows,block.values,block.top,block.stored,block.distinct,block.baseLive,block.private_⟩
    have tailEnd : t.reg 158=stop := (kept 158 (by decide) (by decide)).trans ((live 158 (by decide) (by decide)).trans end_)
    obtain ⟨z,rest,zSize,last,extended,regs⟩ := ih t middle (g.links path.2)
      (fun a m => (ends a (.tail _ m)).elim g.endpoint) (fun a m k own => g.equation (eqs a (.tail _ m) k own))
      (fun a m => apart a (.tail _ m)) rfl tailEnd ((after _ (by decide)).trans nil_) ((after _ (by decide)).trans zero) rfl
    have body := Routine.seq_runs 5 (edgeArgs.sound 5 args).1 (Routine.seq_runs 5 emit (nextEdge.sound 5 test).1)
    have all_ := Routine.while_step on body rest
    have us : u.size=s.size := congrArg (fun h => h.keys.card) heap
    have ts : t.size=v.size := rfl
    refine ⟨z,all_.mono ?_ ?_,?_,?_,g.trans extended,fun i low => (regs i low).trans (after i low)⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one,perEdge]
      omega
    · rw [samples_cons,List.length_append]
      omega
    · rw [samples_cons,List.length_append]
      omega
    · simpa only [samples_cons,List.reverse_append,List.append_assoc] using last

end DCH.Merger.Physical.PaperReplace.ClippedLookup
