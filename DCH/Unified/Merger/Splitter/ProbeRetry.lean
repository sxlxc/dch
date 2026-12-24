module
public import DCH.Unified.Merger.Splitter.ProbeReplay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree Scalar

def scalarTrial : Code := Routine.seq 26 powersRoutine replayRoutine

def retryBody : Code :=
  Routine.seq 26 scalarTrial (Block.add 2 2 2).code

def repeatedProbeRoutine : Code :=
  Routine.seq 26 (ops [.set 2 1,.set 14 0]).code
    (Routine.repeatWhile (.equal (port 14) (port 0)) 26 retryBody)

variable {n k i need : ℕ} {c d : ProtectedColoring n} {v : Regs}

theorem powersRoutine_runs {s : Mem} {f : Rows} (a : Enc f s v [] []) (hk : v 2 = k) :
    ∃ t u, powersRoutine.Runs s t (16*(k+1)+12) (s.size+(16*(k+1)+12)) ∧
      Enc f t u (Replay.powers (k+1)) [] ∧ u 9 = 2^(k+1) ∧
      Replay.Make 1 [] (k+1) (2^(k+1)) (Replay.powers (k+1)) (3*(k+1)+1) := by
  subst k
  obtain ⟨u,sim,_,out⟩ := powersRoutine_sim v
  obtain ⟨t,run,b⟩ := sim a
  exact ⟨t,u,run,b,out,by simpa [Replay.powers] using Replay.make 0 (v 2+1)⟩

theorem replayRoutine_runs {s : Mem} {f : Rows}
    (a : Enc f s v (Replay.powers (k+1)) []) (input : Input c d k v) (hm : c.Shrinks d) :
    ∃ t u, replayRoutine.Runs s t (151*k+64) (s.size+(151*k+64)) ∧
      t.heap = f ∧ Enc f t u [] [] ∧ Scalar.answer u =
        (Replay.execute c.inspect d.inspect (Replay.powers (k+1)) k (.old (Replay.start n)) none).1 := by
  obtain ⟨u,sim,_,ans⟩ := replayRoutine_sim input hm
  obtain ⟨t,run,b⟩ := sim a
  exact ⟨t,u,run,b.clear,b,ans⟩

theorem trial_sim (input : Input c d k v) (hm : c.Shrinks d) (pos : 0 < k)
    (path : Replay.Path c.inspect d.inspect (.old (Replay.start n)) need i) :
    ∃ u, Sim retryBody v u [] [] [] [] (167*k+95) ∧ Input c d (2*k) u ∧
      Scalar.answer u = if need ≤ k then some i else none := by
  obtain ⟨a,run,same,_⟩ := powersRoutine_sim v
  rw [input.budget] at run
  have ia : Input c d k a := by
    apply Input.keep _ same
    constructor <;> simp +decide [makeInit,ops,Block.eval,input.budget,input.size,
      input.red,input.blue,input.red',input.blue']
  obtain ⟨z,run',iz,ans⟩ := replayRoutine_sim ia hm
  have old : Replay.Agrees n (Replay.radius k) c.inspect c.inspect := fun _ _ => rfl
  have new : Replay.Agrees n (Replay.radius k) d.inspect d.inspect := fun _ _ => rfl
  have eq := path.try (n:=n) (j:=k) (m:=0) (by simp [Replay.Mode.position,Replay.start,Replay.Near])
    (by simpa using old) (by simpa using new)
  rw [(Replay.no_division pos hm old new).2.1,eq] at ans
  refine ⟨_,((run.seq run').seq ((Block.add 2 2 2).sound _)).weaken
    (by change 16*(k+1)+12+1+(151*k+64)+1+1 ≤ _;omega),?_,?_⟩
  · constructor <;> simp +decide [Block.eval,iz.zero,iz.one,iz.budget,iz.size,iz.red,iz.blue,
      iz.red',iz.blue',two_mul]
  · simpa +decide [Scalar.answer,Block.eval] using ans

private theorem retry_sim {k : ℕ} {v : Regs} (input : Input c d k v) (hm : c.Shrinks d) (pos : 0 < k)
    (small : k ≤ 2*(need+1)) (more : v 14 = 0)
    (path : Replay.Path c.inspect d.inspect (.old (Replay.start n)) need i) :
    ∃ u w, Sim (Routine.repeatWhile (.equal (port 14) (port 0)) 26 retryBody) v u [] [] [] [] w ∧
      u 14 ≠ 0 ∧ u 15 = i ∧ w+264*k ≤ 1056*(need+1) := by
  obtain ⟨z,r,iz,ans⟩ := trial_sim input hm pos path
  have go : ∀ {s h}, Enc h s v [] [] → (Comparison.equal (port 14) (port 0)).target s = some true :=
    fun a => by simp [Comparison.target,a.num,more,input.zero]
  by_cases enough : need ≤ k
  · rw [ite_eq_left enough,Scalar.answer] at ans
    split at ans
    · contradiction
    rename_i nz
    refine ⟨z,167*k+95+2+1,?_,nz,Option.some.inj ans,by omega⟩
    intro s f a
    obtain ⟨t,run,b⟩ := r a
    have stop : (Comparison.equal (port 14) (port 0)).target t = some false := by
      simp [Comparison.target,b.num,iz.zero,nz]
    have := run.output_size
    exact ⟨t,(Routine.while_step (go a) run (Routine.while_done stop)).mono le_rfl (by omega),b⟩
  · rw [ite_eq_right enough,Scalar.answer] at ans
    have zero : z 14 = 0 := by split at ans <;> first | assumption | contradiction
    obtain ⟨u,w,loop,bit,out,fee⟩ := retry_sim iz hm (by omega) (by omega) zero path
    refine ⟨u,167*k+95+2+w,?_,bit,out,by omega⟩
    intro s f a
    obtain ⟨t,run,b⟩ := r a
    obtain ⟨y,run',end_⟩ := loop b
    have := run.output_size
    exact ⟨y,(Routine.while_step (go a) run run').mono le_rfl (by omega),end_⟩
termination_by need-k
decreasing_by omega

theorem repeatedProbeRoutine_runs {s : Mem} {f : Rows}
    (a : Enc f s v [] []) (input : Input c d k v) (hm : c.Shrinks d)
    (path : Replay.Path c.inspect d.inspect (.old (Replay.start n)) need i) :
    ∃ t w, repeatedProbeRoutine.Runs s t w (s.size+w) ∧ t.heap = f ∧
      t.reg (port 15) = .scalar i ∧ w ≤ 1056*(need+1) := by
  let init := ops [.set 2 1,.set 14 0]
  have ia : Input c d 1 (init.eval v) := by
    constructor <;> simp +decide [init,ops,Block.eval,input.zero,input.one,input.size,input.red,
      input.blue,input.red',input.blue']
  obtain ⟨u,w,loop,_,rank,fee⟩ :=
    retry_sim ia hm (by decide) (by omega) (by simp [init,ops,Block.eval]) path
  obtain ⟨t,run,b⟩ := ((init.sound v).seq loop) a
  exact ⟨t,_,run,b.clear,by rw [b.num,rank],by change 4+1+w ≤ _;omega⟩

open OracleArray.ProbeTree.Interval

/-- On a successful search, full cutoffs and both clipped snapshots select
the same rank. Each failed trial has already freed its complete workspace. -/
theorem repeated_eq_rank {ι : Type} {links : Links ι ℕ} {L : Layout links} {span : Span L}
    {old new : ProtectedColoring span.size} {prev now : ι → Bool × Bool}
    {s : Mem} {f : Rows} (a : Enc f s v [] []) (input : Input old new k v)
    (keys : Ranked L) (ports : Ports L) (ends : Ends span) (hm : old.Shrinks new)
    (before : Local span old prev) (after : Local span new now)
    (path : Replay.Path old.inspect new.inspect (.old (Replay.start span.size)) need i)
    (lim : need ≤ 2*SplitterTree.limit span.size i+3) (real : new.Uncolored i) :
    ∃ t w, repeatedProbeRoutine.Runs s t w (s.size+w) ∧ t.heap = f ∧
      t.reg (port 15) = .scalar i ∧
      (repeated ports ends prev now (2*span.size+8) 1).1 = some i ∧
      w ≤ 2112*SplitterTree.limit span.size i+4224 := by
  obtain ⟨t,w,run,heap,rank,cost⟩ := repeatedProbeRoutine_runs a input hm path
  refine ⟨t,w,run,heap,rank,?_,by omega⟩
  rw [repeated_eq keys ports ends hm before after _ _ (by decide),
    resolve_eq keys ports ends before after]
  have cap : SplitterTree.limit span.size i ≤ span.size+1 := by
    have := Nat.log2_le_self (min i (span.size+1-i))
    have := real.real
    unfold SplitterTree.limit;omega
  exact (retry_spec keys ends (fun _ => rfl) (fun _ => rfl) path (2*span.size+8) 1
    (by decide) (by omega) (by omega) (by omega)).1


/-- Full scalar cutoffs are a valid implementation of the clipped reads
even on a trial that exhausts its budget without finding a candidate. -/
theorem trial_agrees {guess guess' : OracleArray.Bits} {j m : ℕ}
    {st : Replay.Mode} {flags : Option (List ℕ)}
    (hm : c.Shrinks d) (a : Replay.Prepared c d m flags st) (room : m+j ≤ k)
    (old : Replay.Agrees n (Replay.radius k) c.inspect guess)
    (new : Replay.Agrees n (Replay.radius k) d.inspect guess') :
    Replay.trial c.inspect d.inspect j st = Replay.trial guess guess' j st := by
  induction j generalizing m st flags with
  | zero => cases st <;> rfl
  | succ j ih =>
    have short : m < k := by omega
    obtain ⟨same,_,next⟩ := Replay.issued a short hm old new
    rw [same] at next
    have eq : Replay.tick c.inspect d.inspect st = Replay.tick guess guess' st := by
      cases st with
      | done => rfl
      | old s =>
        rw [Replay.tick,Replay.tick,a.2.1.compare old (by unfold Replay.radius;gcongr;omega)]
      | new s =>
        rw [Replay.tick,Replay.tick,a.2.1.compare new (by unfold Replay.radius;gcongr;omega)]
    rw [Replay.trial,Replay.trial,eq]
    exact ih next (by omega)

theorem replayFrame_runs {ι : Type} {links : Links ι ℕ} {L : Layout links} {span : Span L}
    {old new : ProtectedColoring span.size} {prev now : ι → Bool × Bool}
    {s : Mem} {f : Rows} (a : Enc f s v (Replay.powers (k+1)) []) (input : Input old new k v)
    (keys : Ranked L) (ports : Ports L) (ends : Ends span) (hm : old.Shrinks new)
    (before : Local span old prev) (after : Local span new now) (pos : 0 < k) :
    ∃ t u, replayRoutine.Runs s t (151*k+64) (s.size+(151*k+64)) ∧
      t.heap = f ∧ Enc f t u [] [] ∧ Scalar.answer u = (bounded ports ends prev now k).1 := by
  obtain ⟨t,u,run,heap,enc,ans⟩ := replayRoutine_runs a input hm
  have p := (snapshot_spec keys ends k (col:=old) (prev:=(span.pad old).inspect) (fun _ => rfl)).1
  have q := (snapshot_spec keys ends k (col:=new) (prev:=(span.pad new).inspect) (fun _ => rfl)).1
  rw [←frame_eq keys ports ends before] at p
  rw [←frame_eq keys ports ends after] at q
  have ok : Replay.Prepared old new 0 none (.old (Replay.start span.size)) := by
    have := old.redEnd.isLt
    refine ⟨⟨⟨Nat.zero_le _,le_rfl,Nat.zero_le _,by omega⟩,by decide⟩,?_,trivial⟩
    simp [Replay.Near,Replay.start]
  have exactOld : Replay.Agrees span.size (Replay.radius k) old.inspect old.inspect := fun _ _ => rfl
  have exactNew : Replay.Agrees span.size (Replay.radius k) new.inspect new.inspect := fun _ _ => rfl
  exact ⟨t,u,run,heap,enc,ans.trans (((Replay.no_division pos hm exactOld exactNew).2.1.trans
    (trial_agrees (j:=k) hm ok (by omega) p q)).trans (Replay.no_division pos hm p q).2.1.symm)⟩

end DCH.Unified.Merger.Splitter
