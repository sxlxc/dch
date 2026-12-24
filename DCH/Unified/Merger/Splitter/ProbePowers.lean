module
public import DCH.Unified.Merger.Splitter.ProbeStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

def doubles := ops [.add 9 9 9,.sub 8 1 8]
def powersLoop : Code :=
  repeatWhileNeq (port 8) (port 0) 26
    (Routine.seq 26 ((push true 9).toRoutine 26) doubles.code)

def makeInit := ops [.set 0 0,.set 1 1,.add 2 1 8,.set 9 1]

def Same (m : ℕ) (a b : Regs) := ∀ j : Idx, j.val < m → b j = a j

theorem Same.trans {m : ℕ} {a b c} (h : Same m a b) (k : Same m b c) : Same m a c :=
  fun i hi => (k i hi).trans (h i hi)

theorem powersLoop_sim {p d stop work : ℕ} {xs ys : NumList}
    (m : Replay.Make p xs d stop ys work) (v : Regs) (zero : v 0 = 0) (one : v 1 = 1)
    (count : v 8 = d) (power : v 9 = p) :
    ∃ u, Sim powersLoop v u xs [] ys [] (16*d+1) ∧ Same 8 v u ∧ u 9 = stop := by
  induction m generalizing v with
  | stop =>
    exact ⟨v,Sim.stop (fun h => by rw [h.num,h.num,count,zero]),fun _ _ => rfl,power⟩
  | @next p xs d stop stack work rest ih =>
    have same : Same 8 v (doubles.eval v) := by
      intro j hj
      simp [doubles,ops,Block.eval,Function.update_of_ne (show j ≠ 8 by intro e;subst j;contradiction),
        Function.update_of_ne (show j ≠ 9 by intro e;subst j;contradiction)]
    obtain ⟨u,run,saved,out⟩ := ih (doubles.eval v)
      ((same 0 (by decide)).trans zero) ((same 1 (by decide)).trans one)
      (by simp +decide [doubles,ops,Block.eval,count,one])
      (by simp +decide [doubles,ops,Block.eval,power,two_mul])
    have step : Sim ((push true 9).toRoutine 26) v v xs [] (p::xs) [] 7 := by
      rw [←power]; exact push_sound true 9 v xs []
    have ne : ∀ {s f}, Enc f s v xs [] → s.reg (port 8) ≠ s.reg (port 0) :=
      fun h => by simp only [h.num,count,zero,ne_eq,Word.scalar.injEq,Nat.cast_inj];omega
    refine ⟨u,(Sim.more ne (step.seq (doubles.sound _)) run).weaken ?_,same.trans saved,out⟩
    change 7+1+5+2+(16*d+1) ≤ _
    omega

def drain (b : Bool) : Code := repeatWhileNeq (top b) 26 26 ((pop b 19).toRoutine 26)

theorem drain_sim (b : Bool) (v : Regs) (xs ys : NumList) :
    ∃ u, Sim (drain b) v u (if b then xs else ys) (if b then ys else xs)
      (if b then [] else ys) (if b then ys else []) (9*xs.length+1) ∧ Same 19 v u := by
  induction xs generalizing v with
  | nil => exact ⟨v,Sim.stop (fun h => (pile_test b (xs:=[]) (ys:=ys) h).mpr rfl),fun _ _ => rfl⟩
  | cons n xs ih =>
    obtain ⟨u,run,same⟩ := ih (Function.update v 19 n)
    have first := pop_sound b 19 v n xs ys
    refine ⟨u,(Sim.more (fun h => (pile_test b (xs:=n::xs) (ys:=ys) h).not.mpr (by simp))
      first run).weaken (by rw [List.length_cons];omega),?_⟩
    intro j hj
    rw [same j hj,Function.update_of_ne (show j ≠ 19 by intro e;subst j;contradiction)]

def digit := Block.lt 17 19 (.add 18 18 18)
  (ops [.sub 17 19 17,.add 18 18 18,.add 18 1 18])

def unpackLoop : Code := repeatWhileNeq 24 26 26
  (Routine.seq 26 ((pop true 19).toRoutine 26)
    (Routine.seq 26 ((push false 18).toRoutine 26) digit.code))

theorem unpack_sim (v : Regs) (xs acc : NumList) (one : v 1 = 1) :
    ∃ u, Sim unpackLoop v u xs acc [] (Replay.unpack xs (v 17) (v 18) acc).1
      (26*xs.length+1) ∧ Same 17 v u := by
  induction xs generalizing v acc with
  | nil =>
    exact ⟨v,Sim.stop (fun h => (pile_test true (xs:=[]) (ys:=acc) h).mpr rfl),fun _ _ => rfl⟩
  | cons p xs ih =>
    let a := Function.update v 19 p
    let z := digit.eval a
    have same : Same 17 v z := by
      intro j hj
      simp only [z,digit,Block.eval]
      split <;> simp [ops,Block.eval,a,Function.update_of_ne (show j ≠ 19 by intro e;subst j;contradiction),
        Function.update_of_ne (show j ≠ 17 by intro e;subst j;contradiction),Function.update_of_ne (show j ≠ 18 by intro e;subst j;contradiction)]
    obtain ⟨u,run,keep⟩ := ih z (v 18 :: acc) ((same 1 (by decide)).trans one)
    have eq : (Replay.unpack (p::xs) (v 17) (v 18) acc).1 =
        (Replay.unpack xs (z 17) (z 18) (v 18::acc)).1 := by
      by_cases e : v 17 < p <;>
        simp +decide [Replay.unpack,z,digit,a,Block.eval,ops,e,one,two_mul]
    rw [eq]
    have step : Sim ((push false 18).toRoutine 26) a a xs acc xs (v 18::acc) 7 := by
      have same18 : v 18 = a 18 := by simp +decide [a]
      rw [same18];exact push_sound false 18 a acc xs
    have ne : ∀ {s f}, Enc f s v (p::xs) acc → s.reg 24 ≠ s.reg 26 :=
      fun h => (pile_test true (xs:=p::xs) (ys:=acc) h).not.mpr (by simp)
    refine ⟨u,(Sim.more ne ((pop_sound true 19 v p xs acc).seq (step.seq (digit.sound a)))
      run).weaken ?_,same.trans keep⟩
    change 7+1+(7+1+8)+2+(26*xs.length+1) ≤ _
    rw [List.length_cons];omega

end Scalar
open Scalar

def powersRoutine : Code := Routine.seq 26 makeInit.code powersLoop

def freeStackRoutine : Code := Routine.seq 26 (drain true) (drain false)

theorem powersRoutine_sim (v : Regs) :
    ∃ u, Sim powersRoutine v u [] [] (Replay.powers (v 2+1)) [] (16*(v 2+1)+12) ∧
      Same 8 (makeInit.eval v) u ∧ u 9 = 2^(v 2+1) := by
  have m : Replay.Make 1 [] (v 2+1) (2^(v 2+1)) (Replay.powers (v 2+1)) (3*(v 2+1)+1) := by
    simpa [Replay.powers] using Replay.make 0 (v 2+1)
  obtain ⟨u,loop,same,out⟩ := powersLoop_sim m (makeInit.eval v)
    (by simp +decide [makeInit,ops,Block.eval]) (by simp +decide [makeInit,ops,Block.eval])
    (by simp +decide [makeInit,ops,Block.eval]) (by simp +decide [makeInit,ops,Block.eval])
  exact ⟨u,((makeInit.sound v).seq loop).weaken
    (by change 8+1+(16*(v 2+1)+1) ≤ _;omega),same,out⟩

theorem freeStackRoutine_sim (v : Regs) (xs ys : NumList) :
    ∃ u, Sim freeStackRoutine v u xs ys [] [] (9*(xs.length+ys.length)+3) ∧ Same 19 v u := by
  obtain ⟨a,ra,sa⟩ := drain_sim true v xs ys
  obtain ⟨b,rb,sb⟩ := drain_sim false a ys []
  exact ⟨b,(ra.seq rb).weaken (by omega),sa.trans sb⟩

theorem freeStackRoutine_runs {v : Regs} {xs ys : NumList} {s : Mem} {f : Rows}
    (a : Enc f s v xs ys) :
    ∃ t w, freeStackRoutine.Runs s t w (s.size+w) ∧ t.heap = f ∧
      w = 9*(xs.length+ys.length)+3 ∧ ∀ i : Idx, i.val < 19 → t.reg (port i) = s.reg (port i) := by
  obtain ⟨_,sim,same⟩ := freeStackRoutine_sim v xs ys
  obtain ⟨t,run,out⟩ := sim a
  exact ⟨t,_,run,out.clear,rfl,fun i hi => by rw [out.num,a.num,same i hi]⟩

end DCH.Unified.Merger.Splitter
