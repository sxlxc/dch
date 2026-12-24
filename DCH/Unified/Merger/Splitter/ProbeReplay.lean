module
public import DCH.Unified.Merger.Splitter.ProbeOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

open Replay
variable {n k : ℕ} {c d : ProtectedColoring n} {v u : Regs} {f : Option NumList}

def issueCode : Code :=
  Routine.branch (.equal (port 14) (port 0))
    (Routine.branch (.equal (port 13) (port 0)) (oneCode 4 5) (oneCode 6 7)) (.skip 32 10)

def issueLoop : Code := repeatWhileNeq (port 8) (port 0) 26
  (Routine.seq 26 issueCode (Block.sub 8 1 8).code)

def replayInit := ops [.copy 2 8,.set 10 0,.copy 3 11,.set 12 1,.set 13 0,.set 14 0,.set 15 0]

def answer (v : Regs) : Option ℕ := if v 14 = 0 then none else some (v 15)

theorem issue_sim {st : Mode} {m : ℕ} (input : Input c d k v) (pos : AtMode v st)
    (ready : Prepared c d m f st) :
    let out := issue c.inspect d.inspect (powers (k+1)) f st
    ∃ u w, Sim issueCode v u (source k f) (flags f) (source k out.2.1) (flags out.2.1) w ∧
      Same 10 v u ∧ AtMode u out.1 ∧ w + owed k out.2.1 ≤ owed k f + 102 := by
  cases st with
  | done i =>
    refine ⟨v,1,?_,fun _ _ => rfl,pos,by dsimp only [issue];omega⟩
    unfold issueCode
    exact Sim.branch (flag:=false) (fun h => by simp [Comparison.target,h.num,pos.1,input.zero])
      (simSkip ..)
  | old s =>
    obtain ⟨u,w,run,same,after,fee⟩ := one_sim (r:=4) (b:=5) (c:=c) (v:=v)
      ⟨input.red,input.blue⟩ (by decide) (by decide) input.zero input.one pos.2.2 ready.1 ready.2.2 k
    refine ⟨u,w+1+1,?_,same,?_,by dsimp only [issue];omega⟩
    · unfold issueCode
      apply Sim.branch (flag:=true) (w:=w+1)
      · intro t g a; simp [Comparison.target,a.num,pos.1,input.zero]
      exact Sim.branch (flag:=true) (fun h => by simp [Comparison.target,h.num,pos.2.1,input.zero]) run
    · dsimp only [issue]
      cases e : (one c.inspect (powers (k+1)) f s).1 <;> rw [e] at after
      · exact ⟨after.1,after.2.1⟩
      · exact ⟨after.1.trans pos.1,after.2.1,after.2.2.1⟩
      · exact ⟨after.1.trans pos.1,after.2.1.trans pos.2.1,after.2.2.1⟩
  | new s =>
    obtain ⟨u,w,run,same,after,fee⟩ := one_sim (r:=6) (b:=7) (c:=d) (v:=v)
      ⟨input.red',input.blue'⟩ (by decide) (by decide) input.zero input.one pos.2.2 ready.1 ready.2.2 k
    refine ⟨u,w+1+1,?_,same,?_,by dsimp only [issue];omega⟩
    · unfold issueCode
      apply Sim.branch (flag:=true) (w:=w+1)
      · intro t g a; simp [Comparison.target,a.num,pos.1,input.zero]
      exact Sim.branch (flag:=false) (fun h => by simp [Comparison.target,h.num,pos.2.1,input.zero]) run
    · dsimp only [issue]
      cases e : (one d.inspect (powers (k+1)) f s).1 <;> rw [e] at after
      · exact ⟨after.1,after.2.1⟩
      · exact ⟨after.1.trans pos.1,after.2.1,after.2.2.1⟩
      · exact ⟨after.1.trans pos.1,after.2.1.trans pos.2.1,after.2.2.1⟩

theorem one_length {s : Cursor} {read : OracleArray.Bits} (le : (flags f).length ≤ k+1) :
    (flags (one read (powers (k+1)) f s).2.1).length ≤ k+1 := by
  cases s with
  | grow => simp [one,flags]
  | narrow l h =>
    have bound (xs : NumList) (small : xs.length ≤ k+1) :
        (flags (Replay.narrow read l h xs).2).length ≤ k+1 := by
      cases xs with
      | nil => simp [Replay.narrow,flags]
      | cons q ys =>
        rw [Replay.narrow]
        split <;> simp only [flags,List.length_cons] at small ⊢ <;> omega
    cases f with
    | none => exact bound _ (by simp [unpackLength,powerLength])
    | some => exact bound _ le

theorem decMode {st : Mode} (h : AtMode v st) (w : ℕ) : AtMode (Function.update v 8 w) st := by
  cases st with
  | done => simpa +decide [AtMode] using h
  | old s | new s => cases s <;> simpa +decide [AtMode,AtCursor] using h

theorem loop_sim {st : Mode} {m j : ℕ} (input : Input c d k v) (pos : AtMode v st)
    (ready : Prepared c d m f st) (hm : c.Shrinks d) (room : m+j ≤ k)
    (count : v 8 = j) (len : (flags f).length ≤ k+1) :
    ∃ u g w, Sim issueLoop v u (source k f) (flags f) (source k g) (flags g) w ∧
      Input c d k u ∧ answer u = (execute c.inspect d.inspect (powers (k+1)) j st f).1 ∧
      w ≤ owed k f + 107*j + 1 ∧ (flags g).length ≤ k+1 := by
  induction j generalizing m v f st with
  | zero =>
    refine ⟨v,f,1,Sim.stop (fun h => by rw [h.num,h.num,count,input.zero]),input,?_,by omega,len⟩
    cases st <;> simp [answer,execute,pos.1]; exact pos.2
  | succ j ih =>
    let out := issue c.inspect d.inspect (powers (k+1)) f st
    obtain ⟨a,w,run,keep,next,fee⟩ := issue_sim input pos ready
    have ia : Input c d k a := input.keep (fun i hi => keep i (by omega))
    have ca : a 8 = j+1 := (keep 8 (by decide)).trans count
    let b := Function.update a (8 : Idx) j
    have ib : Input c d k b := ia.keep (by
      intro i hi
      exact Function.update_of_ne (show i ≠ 8 by intro e;subst i;contradiction) _ _)
    have dec : (Block.sub 8 1 8).eval a = b := by simp [Block.eval,b,ca,ia.one]
    have short : m < k := by omega
    have ok : Prepared c d (m+1) out.2.1 out.1 :=
      (issued ready short hm (guess:=c.inspect) (guess':=d.inspect)
        (fun _ _ => rfl) (fun _ _ => rfl)).2.2
    have len' : (flags out.2.1).length ≤ k+1 := by
      cases st with
      | old s => exact one_length (s:=s) (read:=c.inspect) len
      | new s => exact one_length (s:=s) (read:=d.inspect) len
      | done => exact len
    obtain ⟨u,g,l,loop,iu,ans,cost,small⟩ :=
      ih ib (decMode next j) ok (by omega) (by simp [b]) len'
    have sub := (Block.sub 8 1 8).sound (xs:=source k out.2.1) (ys:=flags out.2.1) a
    rw [dec] at sub
    have ne : ∀ {s h}, Enc h s v (source k f) (flags f) → s.reg (port 8) ≠ s.reg (port 0) :=
      fun h => by simp only [h.num,count,input.zero,ne_eq,Word.scalar.injEq,Nat.cast_inj];omega
    refine ⟨u,g,_,Sim.more ne (run.seq sub) loop,iu,?_,?_,small⟩
    · rw [execute];exact ans
    · change w+1+2+2+l ≤ _
      change w+owed k out.2.1 ≤ _ at fee
      omega

theorem run_sim (input : Input c d k v) (hm : c.Shrinks d) :
    ∃ u g w, Sim (Routine.seq 26 replayInit.code issueLoop) v u (powers (k+1)) []
      (source k g) (flags g) w ∧ Input c d k u ∧
      answer u = (execute c.inspect d.inspect (powers (k+1)) k (.old (start n)) none).1 ∧
      w ≤ 133*k+42 ∧ (flags g).length ≤ k+1 := by
  let a := replayInit.eval v
  have ia : Input c d k a := input.keep (by
    intro i hi
    simp [a,replayInit,ops,Block.eval,Function.update_of_ne (show i ≠ 8 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 10 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 11 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 12 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 13 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 14 by intro e;subst i;contradiction),
      Function.update_of_ne (show i ≠ 15 by intro e;subst i;contradiction)])
  have pos : AtMode a (.old (start n)) := by
    simp +decide [a,replayInit,ops,Block.eval,AtMode,start,AtCursor,input.size]
  have ok : Prepared c d 0 none (.old (start n)) := by
    have := c.redEnd.isLt
    refine ⟨⟨⟨Nat.zero_le _,le_rfl,Nat.zero_le _,by omega⟩,by decide⟩,?_,trivial⟩
    simp [Near,start]
  obtain ⟨u,g,w,run,iu,ans,cost,small⟩ :=
    loop_sim (j:=k) ia pos ok hm (by omega)
      (by simp +decide [a,replayInit,ops,Block.eval,input.budget]) (by simp [flags])
  refine ⟨u,g,_,(replayInit.sound _).seq run,iu,ans,?_,small⟩
  rw [owed] at cost
  change 14+1+w ≤ _
  omega

end Scalar
open Scalar

/-- Start from a prepared power chain, and release all remaining powers
and high prefixes on both successful and exhausted trials. -/
def replayRoutine : Code :=
  Routine.seq 26 (Routine.seq 26 replayInit.code issueLoop) freeStackRoutine

theorem replayRoutine_sim {n k : ℕ} {c d : ProtectedColoring n} {v : Regs}
    (input : Input c d k v) (hm : c.Shrinks d) :
    ∃ u, Sim replayRoutine v u (Replay.powers (k+1)) [] [] [] (151*k+64) ∧
      Input c d k u ∧ answer u =
        (Replay.execute c.inspect d.inspect (Replay.powers (k+1)) k (.old (Replay.start n)) none).1 := by
  obtain ⟨a,g,w,run,ia,ans,cost,small⟩ := run_sim input hm
  obtain ⟨u,drain,keep⟩ := freeStackRoutine_sim a (source k g) (flags g)
  have len : (source k g).length ≤ k+1 := by cases g <;> simp [source,powerLength]
  refine ⟨u,(run.seq drain).weaken (by omega),ia.keep (fun i hi => keep i (by omega)),?_⟩
  rw [←ans,Scalar.answer,Scalar.answer,keep 14 (by decide),keep 15 (by decide)]

end DCH.Unified.Merger.Splitter
