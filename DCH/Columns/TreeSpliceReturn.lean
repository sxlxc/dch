module

public import DCH.Columns.TreeZipper
import Mathlib.Tactic

/-! Decode and discharge every suspended concatenation frame. The markers
in the physical nodes distinguish a single red root from a paired descent
and determine the colors to restore. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def encoded (fs : List JoinFrame) := fs.flatMap JoinFrame.crumbs

def joinRecover : List JoinFrame → Tree → Tree
  | [],t => t
  | f::fs,t => joinRecover fs (f.apply t)

def caseTag (n : ℕ) (a b : Code) : Code := .seq (set 2 n) (.branch (.equal 1 2) a b)

def joinPop : Code :=
  let both := .seq (ops [.read 4 2 3,.read 3 0 1]) (caseTag 2 (pairStep red) (pairStep black))
  .seq (load 4 0 1) (caseTag 0 (restore false red) (caseTag 2 (restore true red) both))

theorem joinPop_exec (s : Mem) (f : JoinFrame) (t : Tree) (fs : List Crumb)
    (zip : Zipper s t (f.crumbs++fs)) :
    ∃ u, joinPop.exec s=some u ∧ Zipper u (f.apply t) fs ∧ Outside s.heap u.heap (region f t) ∧ Held s u := by
  cases f with
  | one dir v b =>
    let f : Crumb := ⟨dir,red,v,b⟩
    have frames : Stack s.heap (s.reg 4) (f::fs) := zip.stack
    generalize st : s.reg 4=w at frames
    cases frames with
    | @cons _ tail _ rd _ _ _ _ _ =>
      let z := (s.put 1 (.scalar (tag dir red))).put 2 (.scalar (tag dir red))
      have zz : Zipper z t (f::fs) := ⟨zip.ptr,zip.stored,zip.separate,zip.stack,zip.disjoint⟩
      obtain ⟨u,ev,ok,frame,keep⟩ := zz.link
      refine ⟨u,?_,ok,fun i hi => frame i (fun hit => hi (by
        change i∈(f.names∪∅)∪names t;simp [hit])),?_⟩
      · have first : f.record tail 0=.scalar (tag dir red) := rfl
        cases dir <;> simpa [joinPop,caseTag,load,Script.exec,Merger.Physical.BridgeCode.set,assign,Atom.exec,
          Assignment.eval,Comparison.target,st,rd,first,tag,z,Store.put,f] using ev
      · intro j hj n9
        have n1 : j≠1 := by intro e;subst j;contradiction
        have n2 : j≠2 := by intro e;subst j;contradiction
        exact (keep _ hj n9).trans (by simp [z,Store.put,n1,n2])
  | pair c a x y d =>
    let inner : Crumb := ⟨false,black,y,d⟩
    let outer : Crumb := ⟨true,c,x,a⟩
    have frames : Stack s.heap (s.reg 4) (inner::outer::fs) := zip.stack
    generalize st : s.reg 4=w at frames
    cases frames with
    | @cons _ tail _ rd _ _ _ _ more =>
      cases more with
      | @cons _ next _ ro _ _ _ _ _ =>
        let z := ((s.put 3 (.ptr x.addr)).put 1 (.scalar (tag true c))).put 2 (.scalar 2)
        have zz : Zipper z t ((JoinFrame.pair c a x y d).crumbs++fs) := ⟨zip.ptr,zip.stored,zip.separate,zip.stack,zip.disjoint⟩
        obtain ⟨u,ev,ok,frame,keep⟩ := pairStep_exec z c a x y d t fs zz
        refine ⟨u,?_,ok,frame,?_⟩
        · have first : inner.record (.ptr outer.parent.addr) 0=.scalar (tag false black) := rfl
          have up : inner.record (.ptr outer.parent.addr) 2=.ptr outer.parent.addr := rfl
          have last : outer.record next 0=.scalar (tag true c) := rfl
          cases c <;> simpa [joinPop,caseTag,load,ops,Script.exec,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,
            Comparison.target,st,rd,ro,first,up,last,tag,z,Store.put,Function.update_comm (show (1:Fin 16)≠3 by decide),
            Function.update_comm (show (2:Fin 16)≠3 by decide),Function.update_comm (show (2:Fin 16)≠1 by decide)] using ev
        · intro j hj n9
          have ne (k : Fin 16) (hk : k.val<5) : j≠k := fun eq => by subst k;omega
          exact (keep _ hj n9).trans (by simp [z,Store.put,Function.update_of_ne (ne 1 (by decide)),
            Function.update_of_ne (ne 2 (by decide)),Function.update_of_ne (ne 3 (by decide))])

def joinBody : Code := .seq joinPop (mark 4)
def joinLoop : Routine 16 4 := .repeatWhile active 0 (joinBody.code 0)
def joinReturn : Routine 16 4 := .seq 0 ((mark 4).code 0) joinLoop

theorem stack_append (f g : List Crumb) : stackNames (f++g)=stackNames f∪stackNames g := by
  induction f with
  | nil => simp [stackNames]
  | cons x f ih => simp [stackNames,ih,Finset.union_assoc]

private theorem joinLoop_runs (s : Mem) (t : Tree) (fs : List JoinFrame)
    (zip : Zipper s t (encoded fs)) (flag : active.target s=some (decide (s.reg 4≠.nil))) :
    ∃ u, joinLoop.Runs s u ((joinBody.cost+2)*fs.length+1) s.size ∧ Zipper u (joinRecover fs t) [] ∧
      Outside s.heap u.heap (stackNames (encoded fs)∪names t) ∧
      ∀ j : Fin 16, 5≤j.val → j≠9 → j≠10 → j≠11 → u.reg j=s.reg j := by
  induction fs generalizing s t with
  | nil =>
    have st : Stack s.heap (s.reg 4) [] := zip.stack
    generalize eq : s.reg 4=w at st
    cases st
    exact ⟨s,Routine.while_done (by simpa [eq] using flag),zip,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨z,ev,ok,frame,reg⟩ := joinPop_exec s f t (encoded fs) zip
    let m := marked z (z.reg 4)
    have next : Zipper m (f.apply t) (encoded fs) := ⟨ok.ptr,ok.stored,ok.separate,ok.stack,ok.disjoint⟩
    have exec : joinBody.exec s=some m := by simp only [joinBody,Script.exec,ev,Option.bind_some,mark_exec z 4 (by decide),m]
    have more := active_marked z (z.reg 4)
    obtain ⟨u,run,done_,fr,pres⟩ := ih m _ next more
    have go : active.target s=some true := by
      have st : Stack s.heap (s.reg 4) (f.crumbs++encoded fs) := zip.stack
      have ne : s.reg 4≠.nil := by
        generalize e : s.reg 4=w at st ⊢
        cases f <;> cases st <;> simp
      simpa [ne] using flag
    obtain ⟨body,size⟩ := joinBody.sound 0 exec
    have both := Routine.while_step go body run
    refine ⟨u,both.mono (by rw [List.length_cons,Nat.mul_succ];omega) (by simp [size]),done_,?_,?_⟩
    · apply frame.compose fr <;> intro i hi <;>
        simp only [encoded,List.flatMap_cons,stack_append,JoinFrame.apply_names,region,Finset.mem_union] at hi ⊢ <;> tauto
    · intro j hj n9 n10 n11
      exact (pres _ hj n9 n10 n11).trans ((show m.reg j=z.reg j by simp [m,marked,Store.put,n10,n11]).trans (reg _ hj n9))

theorem joinReturn_runs (s : Mem) (t : Tree) (fs : List JoinFrame) (zip : Zipper s t (encoded fs)) :
    ∃ u, joinReturn.Runs s u ((mark 4).cost+1+((joinBody.cost+2)*fs.length+1)) s.size ∧
      Zipper u (joinRecover fs t) [] ∧ Outside s.heap u.heap (stackNames (encoded fs)∪names t) ∧
      ∀ j : Fin 16, 5≤j.val → j≠9 → j≠10 → j≠11 → u.reg j=s.reg j := by
  let m := marked s (s.reg 4)
  have zm : Zipper m t (encoded fs) := ⟨zip.ptr,zip.stored,zip.separate,zip.stack,zip.disjoint⟩
  obtain ⟨u,r,out,fr,save⟩ := joinLoop_runs m t fs zm (active_marked s _)
  exact ⟨u,(Routine.seq_runs 0 (((mark 4).sound 0 (mark_exec s 4 (by decide))).1) r).mono le_rfl (max_self _).le,out,fr,
    fun j hj n9 n10 n11 => (save _ hj n9 n10 n11).trans (by simp [m,marked,Store.put,n10,n11])⟩

end DCH.Columns.TreeMachine
