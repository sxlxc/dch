module

public import DCH.Queries.Machine.DirectedLower
public import DCH.Parametric.VerticalPathMachine
public import DCH.Machine.HeapFrame
import Mathlib.Tactic

/-! Consume the temporary path of a vertical query, calling the physical
secondary at each resident handle and returning every temporary record. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.VerticalFold
open PointerMachine IntervalTree Merger.Physical.BridgeCode
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (OwnedStack listRow)
abbrev mergeMem (s : Store 15 4) := Store.base (K:=4) s

abbrev Local := Store 15 4
abbrev Mem (K : ℕ) := Store (15+K) 4
abbrev Code := Script 15 4

-- Ports 0--2 serve the secondary. Ports 3--5 hold the accumulated answer.
-- Register 11 points to the next temporary record, 13 is the loop flag, and 14 is null.
def prepare : Code := ops [.read 11 0 0,.read 11 1 12,
  .assignment (.copy 6 1),.assignment (.copy 7 2)]

def freeHead : Routine 15 4 := ⟨2,0,fun i => if i=0 then .release 11 1 else .halt⟩

def flag (w : Word) := if w=.nil then Word.scalar 0 else Word.nil

def testHead : Code := .branch (.equal 11 14) (assign (.constant 0 13)) (assign (.clear 13))

def advance : Code := .seq (assign (.copy 12 11)) testHead

def pop : Routine 15 4 := .seq 0 (prepare.code 0) (.seq 0 freeHead (advance.code 0))

def save : Code := ops [.assignment (.copy 0 3),.assignment (.copy 1 4),.assignment (.copy 2 5)]

def combine : Routine 15 4 := .seq 0 (((VerticalMerge.select (F:=4)).code 0).bank 4) (save.code 0)

def body (Q : Routine (15+K) 4) : Routine (15+K) 4 :=
  .seq (Fin.castAdd K 0) (pop.bank K) (.seq (Fin.castAdd K 0) Q (combine.bank K))

def loop (Q : Routine (15+K) 4) : Routine (15+K) 4 :=
  .repeatWhile (.equal (Fin.castAdd K 13) (Fin.castAdd K 14)) (Fin.castAdd K 0) (body Q)

def Ready (s : Local) (n d : ℝ) (w : Word) (a : Option Point) :=
  VerticalMerge.Probe (mergeMem s) n d ∧ VerticalMerge.Candidate (mergeMem s) a ∧ s.reg 11=w ∧ s.reg 13=flag w ∧ s.reg 14=.nil

private theorem test_exec {s : Local} (zero : s.reg 14=.nil) :
    testHead.exec s=some (s.put 13 (flag (s.reg 11))) := by
  by_cases eq : s.reg 11=.nil <;> simp [testHead,assign,Script.exec,Atom.exec,Comparison.target,
    Assignment.eval,flag,eq,zero]

private theorem pop_runs {s : Local} {a i : ℕ} {tail : Word}
    (cur : s.reg 11=.ptr a) (cell : s.heap.lookup a=some (listRow (.ptr i) tail)) (zero : s.reg 14=.nil) :
    ∃ u, pop.Runs s u 16 s.size ∧ u.heap=s.heap.erase a ∧ u.reg 0=.ptr i ∧
      u.reg 1=s.reg 6 ∧ u.reg 2=s.reg 7 ∧ (∀ j : Fin 15, 3≤j.val → j.val≤7 → u.reg j=s.reg j) ∧
      u.reg 11=tail ∧ u.reg 13=flag tail ∧ u.reg 14=.nil := by
  let v := (((s.put 0 (.ptr i)).put 12 tail).put 1 (s.reg 6)).put 2 (s.reg 7)
  have prep : prepare.exec s=some v := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,Function.update,cur,cell,listRow]
  let z : Local := {v with heap:=s.heap.erase a}
  have live := Finmap.mem_of_lookup_eq_some cell
  have drop : freeHead.machine.step (freeHead.state freeHead.first v)=some (freeHead.state (1 : Fin 2) z) := by
    simp [freeHead,Routine.machine,Routine.state,PointerMachine.step,v,z,Store.put,Function.update,cur,live]
  have shrink : z.size≤s.size := by
    change (s.heap.erase a).keys.card≤s.heap.keys.card
    rw [Finmap.keys_erase]; exact Finset.card_erase_le
  have freed : freeHead.Runs v z 1 s.size :=
    ⟨(1 : Fin 2),rfl,(FingerTree.Code.Flow.Trace.step drop (.refl _)).weaken le_rfl (max_le le_rfl shrink)⟩
  let ready := z.put 11 tail
  let u := ready.put 13 (flag tail)
  have push : advance.exec z=some u := by
    have first : (assign (.copy 12 11)).exec z = some ready := rfl
    rw [advance,Script.exec,first]
    exact test_exec (s:=ready) zero
  have seq := Routine.seq_runs 0 (prepare.sound 0 prep).1 (Routine.seq_runs 0 freed (advance.sound 0 push).1)
  refine ⟨u,seq.mono (by decide) (by omega),rfl,rfl,rfl,rfl,?_,rfl,rfl,zero⟩
  intro j hj hk
  fin_cases j <;> first | rfl | contradiction

private theorem combine_runs {s : Local} {n d : ℝ} {p a : Option Point} {w}
    (hd : 0<d) (ready : Ready s n d w a) (input : PointReply (K:=2) (mergeMem s) p) :
    ∃ u, combine.Runs s u 31 s.size ∧ u.heap=s.heap ∧ Ready u n d w (directedLower (n/d) p a) := by
  obtain ⟨probe,cand,head_,mark,zero⟩ := ready
  obtain ⟨m,run,out,heap,probe'⟩ := VerticalMerge.select_runs hd probe input cand
  have go := ((VerticalMerge.select (F:=4)).code 0).bank_runs (Store.extra (K:=4) (R:=11) s) run
  rw [Store.extend_base] at go
  let z := m.extend (Store.extra (K:=4) (R:=11) s)
  let u := ((z.put 3 (z.reg 0)).put 4 (z.reg 1)).put 5 (z.reg 2)
  have ev : save.exec z=some u := by
    simp [save,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,Function.update]
  have sz : z.size = s.size := congrArg (fun h => h.keys.card) heap
  have copied {b : Option Point} (reply : PointReply (K:=2) m b) : VerticalMerge.Candidate (mergeMem u) b := by
    cases b with
    | none => exact reply
    | some q => exact ⟨reply.1,reply.2.1,reply.2.2⟩
  exact ⟨u,(Routine.seq_runs 0 go (save.sound 0 ev).1).mono (by decide) (show max s.size z.size ≤ s.size by simp [sz]),
    heap,⟨probe'.1,probe'.2⟩,copied out,head_,mark,zero⟩

/-- A read-only secondary can use scratch registers and may allocate temporary
rows. It returns a point reply on ports 0--2 and restores the incoming heap. -/
def Secondary (Q : Routine (15+K) 4) (domain : ℕ → Prop) (resident : ℕ → Finset Point) (base : HeapFrame.Rows 4)
    (time : ℕ → ℕ) (peakExtra : ℕ) := ∀ (s : Mem K) i n d, domain i → 0<d →
    (∀ j row, base.lookup j=some row → s.heap.lookup j=some row) →
    s.base.reg 0=.ptr i → s.base.reg 1=.scalar n → s.base.reg 2=.scalar d →
    ∃ t ans, Q.Runs s t (time i) (s.size+peakExtra) ∧ t.heap=s.heap ∧
      PointReply (K:=2) (mergeMem t.base) ans ∧ DirectionalAnswer (resident i) (n/d) ans ∧
      ∀ j : Fin 15, (3≤j.val ∧ j.val≤7) ∨ j.val=11 ∨ j.val=13 ∨ j.val=14 → t.base.reg j=s.base.reg j

private theorem owned_kept {base h w xs} (stack : OwnedStack base h w xs) :
    ∀ j r, base.lookup j=some r → h.lookup j=some r := by
  induction stack with
  | nil => exact fun _ _ h => h
  | @cons prev _ _ _ _ ih =>
    intro j r cell
    have old := ih _ _ cell
    have ne : j ≠ IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine.fresh prev := by
      intro eq
      exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) (eq ▸ Finmap.mem_of_lookup_eq_some old :
        IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine.fresh prev ∈ prev.keys))
    exact (Finmap.lookup_insert_of_ne _ ne).trans old

private theorem owned_nil {base h w} (v : OwnedStack base h w []) : w=.nil ∧ h=base := by
  cases v
  exact ⟨rfl,rfl⟩

def covering (resident : ℕ → Finset Point) (ids : List ℕ) (start : Finset Point) :=
  ids.foldl (fun S i => resident i ∪ S) start

def work (time : ℕ → ℕ) (ids : List ℕ) := (ids.map (fun i => time i + 51)).sum

/-- Fold the actual secondary calls, retiring the stack against the original
heap. The budget includes every loop test, release and score comparison. -/
theorem loop_runs {Q : Routine (15+K) 4} {domain resident base time peakExtra} (sec : Secondary Q domain resident base time peakExtra)
    {s : Mem K} {ids w n d a S} (stack : OwnedStack base s.heap w ids) (allowed : ∀ i ∈ ids, domain i) (hd : 0<d)
    (ready : Ready s.base n d w a) (valid : DirectionalAnswer S (n/d) a) :
    ∃ t ans, (loop Q).Runs s t (work time ids+1) (s.size+peakExtra) ∧
      Ready t.base n d .nil ans ∧ DirectionalAnswer (covering resident ids S) (n/d) ans ∧ t.heap=base := by
  induction ids generalizing s w a S with
  | nil =>
    have nils := owned_nil stack
    rw [nils.1] at ready
    have mark := ready.2.2.2.1
    have zero := ready.2.2.2.2
    have test : (Comparison.equal (Fin.castAdd K 13) (Fin.castAdd K 14)).target s=some false := by
      change (some (decide (s.base.reg 13=s.base.reg 14)))=some false
      simp [mark,zero,flag]
    exact ⟨s,a,(Routine.while_done test).mono (by simp [work]) (by omega),ready,valid,nils.2⟩
  | cons i ids ih =>
    obtain ⟨addr,tail,rfl,cell,left⟩ := stack.pop
    obtain ⟨probe,cand,cur,mark,zero⟩ := ready
    have test : (Comparison.equal (Fin.castAdd K 13) (Fin.castAdd K 14)).target s=some true := by
      change (some (decide (s.base.reg 13=s.base.reg 14)))=some true
      simp [mark,zero,flag]
    obtain ⟨b,popRun,heap,handle,x,y,held,ptr,marked,nilreg⟩ := pop_runs cur cell zero
    have popCall := pop.bank_runs s.extra popRun
    rw [Store.extend_base] at popCall
    let z := b.extend s.extra
    have zb : z.base=b := Store.base_extend ..
    have left' : OwnedStack base z.heap tail ids := heap ▸ left
    obtain ⟨v,p,call,rest,rp,ok,keep⟩ := sec z i n d (allowed i List.mem_cons_self) hd (owned_kept left') (zb ▸ handle)
      (zb ▸ x.trans probe.1) (zb ▸ y.trans probe.2)
    have reg (j : Fin 15) (lo : 3≤j.val) (hi : j.val≤7) :
        v.base.reg j=s.base.reg j := (keep j (.inl ⟨lo,hi⟩)).trans (zb ▸ held j lo hi)
    have pos : Ready v.base n d tail a := by
      refine ⟨⟨(reg 6 (by decide) (by decide)).trans probe.1,(reg 7 (by decide) (by decide)).trans probe.2⟩,?_,
        (keep 11 (by decide)).trans (zb ▸ ptr),(keep 13 (by decide)).trans (zb ▸ marked),
        (keep 14 (by decide)).trans (zb ▸ nilreg)⟩
      cases a with
      | none => exact (reg 3 (by decide) (by decide)).trans cand
      | some q => exact ⟨(reg 3 (by decide) (by decide)).trans cand.1,(reg 4 (by decide) (by decide)).trans cand.2.1,
          (reg 5 (by decide) (by decide)).trans cand.2.2⟩
    obtain ⟨c,combineRun,doneHeap,next⟩ := combine_runs hd pos rp
    have combined := combine.bank_runs v.extra combineRun
    rw [Store.extend_base] at combined
    let m := c.extend v.extra
    have mb : m.base=c := Store.base_extend ..
    have mh : m.heap=z.heap := doneHeap.trans rest
    obtain ⟨t,ans,more,done_,answer,finalHeap⟩ := ih (s:=m) (mh ▸ left') (fun j hj => allowed j (.tail _ hj)) (mb ▸ next) (directedLower_valid ok valid)
    have small : z.size≤s.size := popRun.output_size
    have lastSize : m.size=z.size := congrArg (fun h => h.keys.card) mh
    have vs : v.size=z.size := congrArg (fun h => h.keys.card) rest
    have one := Routine.seq_runs (Fin.castAdd K 0) popCall (Routine.seq_runs (Fin.castAdd K 0) call combined)
    have walk := Routine.while_step test one more
    refine ⟨t,ans,walk.mono ?_ ?_,done_,answer,finalHeap⟩
    · simp [work]; omega
    · change max (max s.size (max s.base.size (max (z.size+peakExtra) v.base.size))) (max m.size (m.size+peakExtra)) ≤ _
      change max (max s.size (max s.size (max (z.size+peakExtra) v.size))) (max m.size (m.size+peakExtra)) ≤ _
      omega

end DCH.Primal.Physical.VerticalFold
