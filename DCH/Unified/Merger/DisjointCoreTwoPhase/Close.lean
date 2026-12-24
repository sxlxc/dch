module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical
open Shadow (lineWord)

open FingerTree24SplitJoin (Rep)
open SplitterIO (allBoth)
open DCH.Unified.JoinDelete (rCopy rCopy_runs)

def anchor : Fin R_core := ⟨0,by have := hregs;omega⟩

theorem apart (i : Fin R_core) (j : Fin 32) : slot i ≠ port j := by
  intro eq
  have e := congrArg Fin.val eq
  change Color.R + i.val = j.val at e
  unfold Color.R at e
  omega

def closeIfOpen (closed : Bool) : Machine :=
  if closed then .skip _ _ else embed fastSplitter.close

def atTree (s : State) (z : SiteData) (c : ProtectedColoring z.entries.length) :=
  if z.closed then
    ∃ old, fastSplitter.closed (s.reg (port 0)) z.entries old z.splitterPhi z.storage ∧
      old.Shrinks c
  else ∃ p, Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25) z.entries p z.storage ∧
    z.splitterPhi = fastSplitter.openPhi z.entries p

variable {s : State} {z : SiteData} {f : Heap} {c : ProtectedColoring z.entries.length}

theorem closeIfOpen_runs (rep : atTree s z c) (sp : Split s.heap z.storage f) :
    ∃ t p h old, (closeIfOpen z.closed).Runs s t 42 (s.size+1) ∧
      saved t = saved s ∧ Split t.heap h f ∧ p ≤ z.splitterPhi ∧
      fastSplitter.closed (t.reg (port 0)) z.entries old p h ∧ old.Shrinks c := by
  unfold atTree at rep
  unfold closeIfOpen
  split at rep <;> rename_i tag
  · obtain ⟨old,stored,shrinks⟩ := rep
    rw [ite_eq_left tag]
    exact ⟨s,_,_,old,(Routine.skip_runs s).mono (by decide) (by omega),rfl,sp,
      le_rfl,stored,shrinks⟩
  obtain ⟨p,stored,eq⟩ := rep
  rw [ite_eq_right tag]
  obtain ⟨u,q,h,go,hp,sep,tree,paid,_⟩ :=
    fastSplitter.close_constant (s:=low s) stored sp.eq sp.sep
  obtain ⟨t,run,out,k⟩ := embed_runs go
  have heap : t.heap = u.heap := congrArg Store.heap out
  refine ⟨t,q,h,allBoth _,run,k,⟨heap.trans hp,sep⟩,paid.trans_eq eq.symm,?_,
    Nat.le_of_lt_succ c.redEnd.isLt,Nat.zero_le _⟩
  change fastSplitter.closed ((low t).reg 0) _ _ _ _
  rwa [out]

open FingerTree24Mut (Step)
def lines : Splitter.Micro := .seqList [
  .read 6 2 4,.read 6 3 5,.const Kind.established.code 8,.read 4 0 9,.read 5 0 10,
  .ifEq 9 8 (.read 4 2 4) (.clear 4),.ifEq 10 8 (.read 5 2 5) (.clear 5)]

theorem kind_established (k : Kind) : k.code = Kind.established.code ↔ k = .established := by
  cases k <;> norm_num [Kind.code]

def loadLines : Machine :=
  .seq (port 27) (rCopy (slot anchor) (port 6)) (embed (lines.toRoutine 27))

def Headers (f : Heap) (z : SiteData) :=
  ∃ p q l r w a b, f.lookup z.addr = some (siteRow z p q l r w) ∧
    f.lookup z.lo.addr = some (boundRow z.lo a) ∧ f.lookup z.hi.addr = some (boundRow z.hi b)

theorem loadLines_runs (cur : saved s anchor = .ptr z.addr) (rows : Headers s.heap z) :
    ∃ t, loadLines.Runs s t 17 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      t.reg (port 0) = s.reg (port 0) ∧ t.reg (port 4) = lineWord (facingLine z.lo) ∧
      t.reg (port 5) = lineWord (facingLine z.hi) := by
  obtain ⟨p,q,l,r,w,a,b,head,left,right⟩ := rows
  let u := s.put (port 6) (s.reg (slot anchor))
  have ptr : (low u).reg 6 = .ptr z.addr :=
    by
      change Function.update s.reg (port 6) (s.reg (slot anchor)) (port 6) = _
      rw [Function.update_self];exact cur
  let a := (((low u).put 4 (.ptr z.lo.addr)).put 5 (.ptr z.hi.addr)).put 8
    (.scalar Kind.established.code)
  let b := (a.put 9 (.scalar z.lo.kind.code)).put 10 (.scalar z.hi.kind.code)
  let v := (b.put 4
    (lineWord (facingLine z.lo))).put 5 (lineWord (facingLine z.hi))
  have ev : lines.exec (low u) = some v := by
    have e : (low u).heap = s.heap := rfl
    have x : siteRow z p q l r w 2 = .ptr z.lo.addr := rfl
    have y : siteRow z p q l r w 3 = .ptr z.hi.addr := rfl
    have tag (d : BoundRec) (w : Word) : boundRow d w 0 = .scalar d.kind.code := rfl
    simp +decide [lines,Step.seqList,Step.exec,Store.put,v,a,b,ptr,e,head,left,right,x,y,
      tag,kind_established,facingLine]
    split_ifs <;> simp_all +decide [kind_established] <;> rfl
  have go : (lines.toRoutine 27).Runs (low u) v 15 u.size := (Step.sound _ _ ev).1
  obtain ⟨t,call,out,k⟩ := embed_runs go
  have keep : saved u = saved s := by funext i;exact Function.update_of_ne (apart i 6) ..
  refine ⟨t,(Routine.seq_runs (port 27) (rCopy_runs s (slot anchor) (port 6)) call).mono
    le_rfl (max_le le_rfl le_rfl),show (low t).heap = v.heap from congrArg Store.heap out,k.trans keep,?_⟩
  change (low t).reg 0 = _ ∧ (low t).reg 4 = _ ∧ (low t).reg 5 = _
  rw [out]
  refine ⟨?_,rfl,rfl⟩
  change Function.update s.reg (port 6) (s.reg (slot anchor)) (port 0) = _
  exact Function.update_of_ne (fun e => (by decide : (0:ℕ) ≠ 6) (congrArg Fin.val e)) ..

end DCH.Unified.Merger.DisjointCoreTwoPhase
