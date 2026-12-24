module

public import DCH.Merger.Machine.RetainedRows
public import DCH.Machine.Untouched
import Mathlib.Tactic

/-! A fixed constant-time program for a replacement retaining its
coordinate, valid with either one or two source occurrences. It reads
the protected caller base, reuses the source shell and public handle,
publishes the preferred current base, and returns an empty report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Register
open scoped Classical

def protectF (d : Bool) : Fragment := ⟨_,instruction (protect d),entry _ 0,entry _ 2,
  Flow.halt _ (b:=2) rfl rfl ⟨fun _ => .nil,∅⟩⟩
def rebaseF : Fragment := ⟨_,instruction Rebase.blocks,entry _ 0,entry _ 3,
  Flow.halt _ (b:=3) rfl rfl ⟨fun _ => .nil,∅⟩⟩
def chooseF : Fragment := ⟨_,instruction reconcile,entry _ 0,entry _ 7,
  Flow.halt _ (b:=7) rfl rfl ⟨fun _ => .nil,∅⟩⟩
def routeF (d : Bool) := Fragment.straight [.copy 0 8,.read 0 (side d) 0]
def reload := Fragment.straight [.copy 8 0]
def finish := Fragment.straight [.clear 2]
def program (d : Bool) := (protectF d).seq ((routeF d).seq (rebaseF.seq (reload.seq (chooseF.seq finish))))

theorem choose_keeps (r : Fin 10) (reg : r=0 ∨ r=9) {s t : Memory} {k : ℕ} (go : HandleWalk 0 7 s t k) :
    t.regs r=s.regs r := by
  apply trace_reg r go
  apply static_reg reconcile
  intro b op h l
  have table (i : Fin 8) : ((reconcile i).ops.all (fun op => decide ((op.instr (0 : Fin 1)).destination≠some r)))=true := by
    rcases reg with rfl|rfl <;> fin_cases i <;> rfl
  have same : l=0 := Subsingleton.elim ..
  subst l
  exact of_decide_eq_true (List.all_eq_true.mp (table b) op h)

def ownership (d : Bool) (old x : Cell) (other : Option Cell) := owners d (Rebase.withBase old x) other
def finalHeap (h : Storage) (d : Bool) (a oldBase : ℕ) (old x : Cell) (other : Option Cell) :=
  resulting (Rebase.renew h old x (guard other)) a (preferred (ownership d old x other) oldBase)

theorem run (d : Bool) (m : Memory) (a oldBase : ℕ) (old x : Cell) (other : Option Cell)
    (history : Valid m.heap a old.point oldBase (owners d old other)) (fresh : HasPayload m.heap x) (same : x.point=old.point)
    (separate : a≠old.addr ∧ a≠x.addr ∧ old.addr≠x.addr)
    (opp : ∀ y, other=some y → y.addr≠old.addr ∧ y.addr≠x.addr ∧ y.addr≠a)
    (at_ : m.regs 0=.ptr a) (arg : m.regs 1=.ptr x.addr) :
    ∃ n c, (program d).Runs m n 37 m.heap.keys.card ∧
      preferred (ownership d old x other) oldBase=some c ∧ n.heap=finalHeap m.heap d a oldBase old x other ∧
      Valid n.heap a old.point c.base (ownership d old x other) ∧ n.regs 0=.ptr a ∧ n.regs 2=.nil ∧ n.regs 9=m.regs 9 := by
  have curr : (owners d old other).atSide d=some old := by cases d <;> rfl
  have opposite : (owners d old other).atSide (!d)=other := by cases d <;> rfl
  have oldData := (history.rows d old curr).2
  obtain ⟨s,guarded,hs,protected_,stay⟩ := protect_run m d at_ history.toFields (fun y hy => (history.rows _ y hy).2.1)
  have first : (protectF d).Runs m s 5 m.heap.keys.card := guarded
  let t := (s.set 8 (.ptr a)).set 0 (.ptr old.addr)
  have s0 := (stay 0 (by decide) (by decide)).trans at_
  have ptr : FingerTree.Code.read s.heap a (side d)=some (.ptr old.addr) := by simpa [hs,curr,ptr] using history.shell d
  have rd := doRead (src:=0) (dst:=0) (s.set 8 (.ptr a)) (show (s.set 8 (.ptr a)).regs 0=.ptr a by simp [Memory.set,Function.update,s0]) ptr
  have prepare : (routeF d).Runs s t 3 s.heap.keys.card := by
    simpa [routeF,Op.allocations] using Fragment.straight_run (ops:=[.copy 0 8,.read 0 (side d) 0]) (m:=s) (n:=t) (by
      have copy : (Op.copy 0 8).apply s=some (s.set 8 (.ptr a)) := by simp [Op.apply,Memory.set,s0]
      simp [runOps,copy,rd,t])
  let u := Rebase.output t old x (guard other)
  have new_ : rebaseF.Runs t u 9 t.heap.keys.card :=
    Rebase.run t old x (guard other) (hs ▸ oldData) (hs ▸ fresh) (by simp [t,Memory.set])
      (by simpa [t,Memory.set,Function.update] using (stay 1 (by decide) (by decide)).trans arg)
      (by simpa [t,Memory.set,Function.update,guard,opposite] using protected_)
  let v := u.set 0 (.ptr a)
  have eight : u.regs 8=.ptr a := by simp [u,t,Rebase.output,Memory.set,Function.update]
  have reload_ : reload.Runs u v 2 u.heap.keys.card := by
    simpa [reload,Op.allocations] using Fragment.straight_run (ops:=[.copy 8 0]) (m:=u) (n:=v) (by simp [runOps,Op.apply,eight,v,Memory.set])
  let o := ownership d old x other
  have hv : v.heap=Rebase.renew m.heap old x (guard other) := by simp [v,u,Rebase.output,t,Memory.set,hs]
  obtain ⟨fields,rows⟩ := renew_rows history fresh same separate (fun y hp => ⟨(opp y hp).1,(opp y hp).2.1⟩)
  obtain ⟨w,choose,hw⟩ := reconcile_run v (o:=o) (by simp [v,Memory.set]) (hv ▸ fields) (fun b y hh => hv ▸ (rows b y hh).2.1)
  have pick : chooseF.Runs v w 11 v.heap.keys.card := choose
  let n := w.set 2 .nil
  have last : finish.Runs w n 2 w.heap.keys.card := by
    simpa [finish,Op.allocations] using Fragment.straight_run (ops:=[.clear 2]) (m:=w) (n:=n) rfl
  have walk := Fragment.join first (Fragment.join prepare (Fragment.join new_ (Fragment.join reload_ (Fragment.join pick last))))
  obtain ⟨c,choice⟩ : ∃ c, preferred o oldBase=some c := by
    cases h : preferred o oldBase with
    | none =>
      obtain ⟨l,r⟩ := preferred_none h
      cases d <;> simp [o,ownership,owners] at l r
    | some c => exact ⟨c,rfl⟩
  have distinct (b : Bool) (y : Cell) (hold : o.atSide b=some y) : y.addr≠a ∧ y.base≠a := by
    have bas := (rows b y hold).2.2
    refine ⟨?_,Retire.base_away fields bas⟩
    by_cases eq : b=d
    · subst b
      have identity : Rebase.withBase old x=y := by cases d <;> simpa [o,ownership,owners,Owners.atSide] using hold
      exact identity ▸ separate.1.symm
    · have other_ : other=some y := by cases b <;> cases d <;> simp_all [o,ownership,owners,Owners.atSide]
      exact (opp y other_).2.2
  have cap := new_.last_size
  have wh := pick.last_size
  have uv : v.heap=u.heap := rfl
  have th : t.heap=s.heap := rfl
  have w9 := choose_keeps 9 (.inr rfl) choose
  have w0 := choose_keeps 0 (.inl rfl) choose
  refine ⟨n,c,walk.weaken (by decide) ?_,choice,?_,?_,?_,?_,?_⟩
  · have cu : u.heap.keys.card≤m.heap.keys.card := cap.trans_eq (congrArg (fun h : Storage => h.keys.card) (th.trans hs))
    have cw : w.heap.keys.card≤m.heap.keys.card := wh.trans (uv ▸ cu)
    simp only [max_le_iff]; aesop
  · change w.heap=_
    rw [hw,hv];rfl
  · change Valid w.heap _ _ _ _
    rw [hw,hv,choice]
    exact reconcile_valid fields rows choice distinct
  · simp [n,Memory.set,Function.update,w0,v]
  · simp [n,Memory.set]
  · simpa [n,Memory.set,Function.update,w9,v,u,t,Rebase.output] using stay 9 (by decide) (by decide)

end DCH.Merger.Physical.SharedHandle.Retained
