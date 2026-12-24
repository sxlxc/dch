module

public import DCH.Hull.ChartArena
public import DCH.Incremental.VerticalMachine
public import DCH.Incremental.ContactMachine
import Mathlib.Tactic

/-! Linear-size read-only hull snapshots for arbitrary finite sets. Each
chart header selects both native incremental indexes. The copy of the chart
root into port zero is the only connection between the caller and a lookup. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.StaticQueries
open PointerMachine HeapFrame Incremental IntervalTree ChartEdits ChartArena
open Workspace Sampling

abbrev Local := Store 12 4
abbrev Mem := Memory 11 4

def root (k : ChartEdits.Key) : Fin 20 := Fin.natAdd 12 (number k)
def slot (k : ChartEdits.Key) : Fin 11 := Fin.natAdd 3 (number k)

def indexed (h : Rows 4) (a : ℕ) (S : Finset Point) :=
  VerticalMachine.At h a S ∧ ContactMachine.At h a S

private theorem tree_exists (S : Finset Point) : ∃ t, Incremental.Rep t S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,Incremental.upperChain.empty_rep⟩
  | insert p B fresh ih =>
    obtain ⟨t,rep⟩ := ih
    exact ⟨_,Incremental.addPoint_correct rep fresh⟩

private theorem extend_index (h : Rows 4) (S : Finset Point) :
    ∃ u a, indexed u a S ∧ (∀ i r, h.lookup i=some r → u.lookup i=some r) ∧
      u.keys.card ≤ h.keys.card+6*(1+S.card) := by
  obtain ⟨t,rep⟩ := tree_exists S
  let c := ContactMachine.image h none t
  obtain ⟨contact,keep₁,size₁⟩ := ContactMachine.image_spec h none t
  let header := Function.update (fun _ : Fin 4 => Word.nil) 2 (.ptr c.2)
  obtain ⟨u,a,v,keep₂,⟨r,rd,ext⟩,size₂⟩ := VerticalMachine.snapshot c.1 header rep
  refine ⟨u,a,⟨v,t,rep,?_⟩,fun i row lk => keep₂ i row (keep₁ i row lk),?_⟩
  · exact ⟨c.2,r,rd,(ext 2 (by decide)).trans (by simp [header]),contact.mono keep₂⟩
  · have sub := rep.size_le
    change c.1.keys.card = h.keys.card+3*t.size+1 at size₁
    omega

def Fits (S : Finset Point) (m : Store 11 4) :=
  m.size≤48*(1+S.card) ∧ ∀ k, (m.reg (slot k)=.nil ∧ chartSet S k.1 k.2=∅) ∨
    ∃ a, m.reg (slot k)=.ptr a ∧ indexed m.heap a (chartSet S k.1 k.2)

private theorem allocateViews (S : Finset Point) (ks : List ChartEdits.Key) :
    ∃ (h : Rows 4) (addr : ChartEdits.Key → ℕ), h.keys.card ≤ ks.length*(6*(1+S.card)) ∧
      ∀ k ∈ ks, indexed h (addr k) (chartSet S k.1 k.2) := by
  induction ks with
  | nil => exact ⟨∅,fun _ => 0,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨a,ptr,bound,valid⟩ := ih
    obtain ⟨b,i,ok,kept,cap⟩ := extend_index a (chartSet S k.1 k.2)
    refine ⟨b,Function.update ptr k i,?_,?_⟩
    · rw [chartCard] at cap
      rw [List.length_cons,Nat.succ_mul]; omega
    · intro j hj
      by_cases eq : j=k
      · subst j; simpa using ok
      · obtain ⟨old,t,rep,contact⟩ := valid j ((List.mem_cons.mp hj).resolve_left eq)
        rw [Function.update_of_ne eq]
        exact ⟨old.mono kept,t,rep,contact.mono kept⟩

theorem empty : Fits ∅ ⟨fun _ => .nil,∅⟩ := by
  refine ⟨by simp [Store.size],fun k => .inl ⟨rfl,by simp [chartSet_eq]⟩⟩

/-- Existence of the static memory image is unconditional in the finite
input set. The bound counts every record of every chart. -/
theorem snapshot (S : Finset Point) : ∃ m, Fits S m := by
  obtain ⟨h,addr,size,valid⟩ := allocateViews S order
  have inj : Function.Injective slot := fun _ _ eq => number_inj ((Fin.natAdd_inj _).mp eq)
  classical
  let reg := Function.extend slot (fun k => Word.ptr (addr k)) (fun _ => .nil)
  refine ⟨⟨reg,h⟩,?_,fun k => .inr ⟨addr k,?_,valid k ?_⟩⟩
  · change h.keys.card ≤ _
    change h.keys.card ≤ 8*(6*(1+S.card)) at size
    omega
  · exact inj.extend_apply (fun j => Word.ptr (addr j)) (fun _ => Word.nil) k
  · obtain ⟨k,b⟩ := k; cases k <;> cases b <;> decide

def selectRoot (k : ChartEdits.Key) (Q : Routine 12 4) : Routine 20 4 :=
  let prep := Assignment.sequence 0 4 [.copy (root k) 0,.clear 3]
  .seq 0 prep (.branch (.equal 0 3) (.skip 20 4) (Q.bank 8))

def kernel : Kernel 11 4 where
  vertical k b := selectRoot (k,b) (VerticalMachine.query.bank 6)
  contact k b := selectRoot (k,b) ContactMachine.query

private theorem local_reply {u : Local} (extra : Fin 8→Word) {a} (out : VerticalFold.SmallReply (K:=9) u a) :
    PointReply (K:=11) (u.extend extra) a := by
  have get (j : Fin 3) : (u.extend extra).reg (port (K:=11) (Fin.castLE (by decide : 3≤9) j)) = u.reg (VerticalFold.smallPort 9 j) := by
    change Fin.addCases (motive:=fun _ => Word) u.reg extra (Fin.castAdd 8 (VerticalFold.smallPort 9 j)) = _
    simp
  cases a with
  | none => exact (get 0).trans out
  | some p => exact ⟨(get 0).trans out.1,(get 1).trans out.2.1,(get 2).trans out.2.2⟩

private theorem select_runs {s : Mem} {S} (k : ChartEdits.Key) (Q : Routine 12 4) (time : ℕ)
    (good : Option Point → Prop) (v : Fits S (saved s)) (nilOK : chartSet S k.1 k.2=∅ → good none)
    (call : ∀ z : Local, z.reg 1=s.reg (port 1) → z.reg 2=s.reg (port 2) →
      z.heap=s.heap → ∀ a, z.reg 0=.ptr a → indexed s.heap a (chartSet S k.1 k.2) →
      ∃ t ans, Q.Runs z t time z.size ∧ t.heap=z.heap ∧ VerticalFold.SmallReply (K:=9) t ans ∧ good ans) :
    ∃ t ans, (selectRoot k Q).Runs s t (time+6) (48*(1+S.card)) ∧
      Fits S (saved t) ∧ PointReply (K:=11) t ans ∧ good ans := by
  let m := (s.put 0 (s.reg (root k))).put 3 .nil
  have prep : Assignment.execute s [.copy (root k) 0,.clear 3]=some m := rfl
  have go := (Assignment.sequence_runs 0 _ prep).1
  have nilreg : m.reg 3=.nil := rfl
  have projected (u : Mem) (j : ChartEdits.Key) : (saved u).reg (slot j)=u.reg (root j) := by
    apply congrArg u.reg
    apply Fin.ext
    simp [root,slot]
    omega
  have cur : m.reg 0=(saved s).reg (slot k) := (projected s k).symm
  have savedRoots (j : ChartEdits.Key) : m.reg (root j)=s.reg (root j) := by
    have ne (i : Fin 12) : root j ≠ Fin.castAdd 8 i := by intro eq; have := congrArg Fin.val eq; simp [root] at this; omega
    exact (Function.update_of_ne (ne 3) ..).trans (Function.update_of_ne (ne 0) ..)
  have valid (u : Mem) (heap : u.heap=s.heap) (held : ∀ j, u.reg (root j)=s.reg (root j)) : Fits S (saved u) := by
    refine ⟨(congrArg (fun h => h.keys.card) heap).le.trans v.1,fun j => ?_⟩
    rw [projected u j,held,←projected s j]
    change (_ ∧ _) ∨ ∃ a, _ ∧ indexed u.heap a _
    rw [heap]; exact v.2 j
  have cap : s.size ≤ 48*(1+S.card) := v.1
  rcases v.2 k with ⟨absent,h⟩ | ⟨i,here,indexed⟩
  · have test : (Comparison.equal 0 3).target m=some true := by simp [Comparison.target,nilreg,cur,absent]
    have walk := Routine.seq_runs 0 go (Routine.branch_runs (Q:=Q.bank 8) test (Routine.skip_runs m))
    exact ⟨m,none,walk.mono (by simp) (by change max s.size (max s.size s.size) ≤ _; simpa only [max_self] using cap),valid m rfl savedRoots,cur.trans absent,nilOK h⟩
  · have test : (Comparison.equal 0 3).target m=some false := by simp [Comparison.target,nilreg,cur,here]
    let b : Local := Store.base (K:=8) m
    obtain ⟨u,ans,run,heap,out,ansOK⟩ := call b rfl rfl rfl i (cur.trans here) indexed
    have lift := Q.bank_runs (Store.extra (K:=8) (R:=12) m) run
    rw [Store.extend_base] at lift
    have walk := Routine.seq_runs 0 go (Routine.branch_runs (P:=Routine.skip 20 4) test lift)
    refine ⟨_,ans,walk.mono (by simp; omega) (by change max s.size (max s.size s.size) ≤ _; simpa only [max_self] using cap),valid _ heap ?_,local_reply _ out,ansOK⟩
    intro j
    exact (Fin.addCases_right (motive:=fun _ => Word) (left:=u.reg) (right:=Store.extra (K:=8) m) (number j)).trans (savedRoots j)

private theorem widen_reply {u : Store 6 4} (extra : Fin 6 → Word) {a}
    (out : VerticalFold.SmallReply (K:=3) u a) :
    VerticalFold.SmallReply (K:=9) (u.extend extra) a := by
  have get (j : Fin 3) : (u.extend extra).reg (VerticalFold.smallPort 9 j) = u.reg (VerticalFold.smallPort 3 j) := by
    change Fin.addCases (motive:=fun _ => Word) u.reg extra (Fin.castAdd 6 (VerticalFold.smallPort 3 j)) = _
    simp
  cases a with
  | none => exact (get 0).trans out
  | some p => exact ⟨(get 0).trans out.1,(get 1).trans out.2.1,(get 2).trans out.2.2⟩

theorem searches (S : Finset Point) :
    VerticalSpec kernel (Fits S) S (190*logBudget S.card) (48*(1+S.card)) ∧
    ContactSpec kernel (Fits S) S (190*logBudget S.card) (48*(1+S.card)) := by
  have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
  constructor
  · constructor
    intro k b s x rep arg
    obtain ⟨n,d,xy,positive,eq⟩ := arg
    obtain ⟨u,a,run,next,out,ok⟩ := select_runs (s:=s) (k,b) (VerticalMachine.query.bank 6)
      (24*logBudget S.card+20) (DirectionalAnswer (chartSet S k b) x) rep (fun empty => empty) (by
        intro z hx hy hh i ptr ix
        let small : Store 6 4 := Store.base (R:=6) (K:=6) z
        have hi : VerticalMachine.At small.heap i (chartSet S k b) := hh ▸ ix.1
        obtain ⟨w,a,go,heap,ans,geom⟩ := VerticalMachine.query_runs hi ⟨n,d,positive⟩ ptr (hx.trans xy.1) (hy.trans xy.2)
        have lifted := VerticalMachine.query.bank_runs (Store.extra (R:=6) (K:=6) z) go
        change (VerticalMachine.query.bank 6).Runs (small.extend (Store.extra (R:=6) (K:=6) z)) _ _ _ at lifted
        dsimp only [small] at lifted
        rw [Store.extend_base,chartCard] at lifted
        exact ⟨_,a,lifted,heap,widen_reply _ ans,eq ▸ geom⟩)
    exact ⟨u,a,run.mono (by omega) le_rfl,next,ok,out⟩
  · constructor
    intro k b s q rep xy
    obtain ⟨u,a,run,next,out,ok⟩ := select_runs (s:=s) (k,b) ContactMachine.query
      (84*logBudget S.card+100)
      (fun a => (Envelope.activity (chartSet S k b) q).Nonempty → BoundAnswer (chartSet S k b) q a)
      rep (fun empty _ => by simp [empty,BoundAnswer,IntervalTree.value,Parametric.rightBound]) (by
        intro z hx hy hh i ptr ix
        have hi : ContactMachine.At z.heap i (chartSet S k b) := hh ▸ ix.2
        simpa only [chartCard] using ContactMachine.query_geometry hi q ptr (hx.trans xy.1) (hy.trans xy.2))
    exact ⟨u,a,run.mono (by omega) le_rfl,next,out,ok⟩

/-- From a linear-size snapshot, the linked public programs answer extreme,
tangent and legal neighbor queries in worst-case logarithmic time. The
postcondition permits any further sequence of queries on the same set. -/
theorem public_queries {S : Finset Point} {s : OuterMem 11 4} {q : Point}
    (rep : Fits S (saved s.base)) (xy : Argument s.base q) (ext : Bool) :
    ∃ u a, (queryProgram kernel ext).Runs s u
      (queryConstant*(190*logBudget S.card+1)) (48*(1+S.card)) ∧
      Fits S (saved u.base) ∧ Output u.base a ∧
      (if ext then ValidAnswer S (.extreme q) a else
        ValidAnswer S (.tangent q) a ∧ ((HullOp.neighbor q).legal S → ValidAnswer S (.neighbor q) a)) := by
  obtain ⟨vertical,contact⟩ := searches S
  have cap : max s.size (48*(1+S.card))=48*(1+S.card) := max_eq_right rep.1
  cases ext with
  | false => simpa only [Bool.false_eq_true,ite_false,cap] using boundary_outer vertical contact xy rep
  | true => simpa only [ite_true,cap] using extreme_outer vertical xy rep

end DCH.Primal.Physical.StaticQueries
