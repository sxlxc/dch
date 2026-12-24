module

public import DCH.JoinDelete.ExtractorDescent
public import DCH.JoinDelete.Reclaim
import Mathlib.Tactic

/-! The density decision at a proper extractor uses the stored hull
lengths of the two children and the union. The strict comparison selects
the rebuild at the same threshold as the logical deletion. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem Code)
open scoped Classical

def operands : Code := ops [.read 12 3 3,.read 12 4 4,.read 3 2 5,.read 4 2 6,.read 12 2 7,
  .assignment (.arithmetic .add 6 6 8),.assignment (.arithmetic .add 8 6 8),
  .assignment (.arithmetic .add 5 8 5),.assignment (.arithmetic .add 7 7 7)]

def gate (R : Routine 16 9) : Routine 16 9 :=
  .seq 0 (operands.code 0) (.branch (.less 5 7) R (.skip ..))

structure Counts (h : Storage) (root child owner : ℕ) (S X : Finset Point) : Prop where
  left : FingerTree.Code.read h root 3=some (.ptr child)
  right : FingerTree.Code.read h root 4=some (.ptr owner)
  inner : FingerTree.Code.read h child 2=some (.scalar (UpperChain S).length)
  extractor : FingerTree.Code.read h owner 2=some (.scalar X.card)
  hull : FingerTree.Code.read h root 2=some (.scalar (UpperChain (S∪X)).length)

def loaded (m : Mem) (child owner : ℕ) (S X : Finset Point) : Mem :=
  let a : ℝ := (vertexFinset S).card
  let b : ℝ := X.card
  let c : ℝ := (vertexFinset (S∪X)).card
  let initial := ((((m.put 3 (.ptr child)).put 4 (.ptr owner)).put 5 (.scalar a)).put 6 (.scalar b)).put 7 (.scalar c)
  let triple := (initial.put 8 (.scalar (b+b))).put 8 (.scalar (b+b+b))
  (triple.put 5 (.scalar (a+(b+b+b)))).put 7 (.scalar (c+c))

theorem operands_exec (m : Mem) {root child owner S X} (arg : m.reg 12=.ptr root)
    (count : Counts m.heap root child owner S X) :
    operands.exec m=some (loaded m child owner S X) ∧
      (Comparison.less 5 7).target (loaded m child owner S X)=some (decide (needsExtraction S X)) := by
  obtain ⟨row,lt_,left⟩ := fetch count.left
  obtain ⟨x,lc,inn⟩ := fetch count.inner
  obtain ⟨y,ly,ext⟩ := fetch count.extractor
  have rootRight := by simpa [FingerTree.Code.read,lt_] using count.right
  have rootCount := by simpa [FingerTree.Code.read,lt_] using count.hull
  constructor
  · simp [operands,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,arg,lt_,lc,ly,left,inn,ext,
      rootRight,rootCount,loaded,chain_length,Store.put,Function.update]
  · have eq : ((vertexFinset S).card+(X.card+(X.card:ℝ)+X.card)<(vertexFinset (S∪X)).card+((vertexFinset (S∪X)).card:ℝ)) ↔ needsExtraction S X := by
      unfold needsExtraction
      exact_mod_cast (show (vertexFinset S).card+(X.card+X.card+X.card)<(vertexFinset (S∪X)).card+(vertexFinset (S∪X)).card ↔
        (vertexFinset S).card+3*X.card<2*(vertexFinset (S∪X)).card by omega)
    simp [Comparison.target,loaded,Store.put,Function.update,eq]

theorem keep_runs (R : Routine 16 9) (m : Mem) {root child owner S X} (arg : m.reg 12=.ptr root)
    (count : Counts m.heap root child owner S X) (stable : ¬ needsExtraction S X) :
    (gate R).Runs m (loaded m child owner S X) 20 m.size := by
  obtain ⟨go,test⟩ := operands_exec m arg count
  rw [decide_eq_false stable] at test
  have kept := Routine.branch_runs (P:=R) (Q:=.skip ..) test (Routine.skip_runs _)
  exact (Routine.seq_runs 0 (operands.sound 0 go).1 kept).mono le_rfl (by simp [loaded,Store.size,Store.put])

theorem rebuild_runs (R : Routine 16 9) (m n : Mem) {root child owner S X t cap} (arg : m.reg 12=.ptr root)
    (count : Counts m.heap root child owner S X) (need : needsExtraction S X)
    (go : R.Runs (loaded m child owner S X) n t cap) : (gate R).Runs m n (t+20) (max m.size cap) := by
  obtain ⟨args,test⟩ := operands_exec m arg count
  rw [decide_eq_true need] at test
  have called := Routine.branch_runs (P:=R) (Q:=.skip ..) test go
  exact (Routine.seq_runs 0 (operands.sound 0 args).1 called).mono (by change 18+1+(t+1)≤_;omega)
    (by simp [loaded,Store.size,Store.put])

def checked (send : Bool) (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) (R : Routine 16 9) : Routine 16 9 :=
  .seq 0 (checkedMode send Q M (resume Q M)) (gate R)

/-- A settled proper fork executes its complete deletion and decides
the keep branch using only the three maintained header counts. -/
theorem checked_keep {σ Q M R} {ops : Operations σ} {left right d live rep cap}
    (send : Bool) (native : Replace M ops d rep cap) (l : Form)
    {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b k,Replaced rep d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ k z b, Extends k z → forest k b → forest z b)
    (opened : OpenSites Q left right d live rep forest cap node pre post v)
    (frame : ∀ h b,forest h b → ∃ x y cm loc' child owner,b.tree=.fork x y cm loc' ∧
      (FingerTree.Code.read h node 2=some (.scalar (UpperChain b.store).length) → Counts h node child owner x.store y.store) ∧
      ¬needsExtraction x.store y.store)
    (room : ∀ (k : Mem) b,forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b,(checked send Q M R).Runs m n (clock b-clock a) cap ∧ clock a≤clock b ∧
      CheckedRun ops live (.branch true l .leaf) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      (send=true → Packet d n.heap (newlyVisible a.store b.store) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧
      Detached d n.heap v.point v.addr ∧ forest n.heap b := by
  dsimp only
  let cert : PhysicalStep σ := fun _ _ _ _ => True
  have ready := (resume_raw native opened).withCertificate (cert:=cert) fun _ _ _ _ _ _ _ _ _ => trivial
  obtain ⟨k,b,go,mon,_,del,alive,packet,ret,stored,old,root,counter,reserve,_,t,_,_,_,_,first,trace⟩ :=
    checked_mode_history send native site forest reopen extend_ cert ready l .leaf (fun _ => cap) room
  obtain ⟨x,y,cm,table,child,owner,shape,counts,stop⟩ := frame _ _ stored
  have call := keep_runs R k root (counts counter) stop
  refine ⟨_,b,(Routine.seq_runs 0 go call).mono ?_ ?_,mon,?_,del,alive,packet,ret,old,stored⟩
  · omega
  · have size := go.output_size
    cases send <;> simp_all
  · exact .finish first (trace.mapStep fun _ _ _ _ s => s.1) (.keep (by simpa [shape,Form.Needs] using stop))

end DCH.JoinDelete.Physical.ExtractorGate
