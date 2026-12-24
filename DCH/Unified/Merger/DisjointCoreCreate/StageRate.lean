module
public import DCH.Unified.Merger.DisjointCoreCreate.Clear
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (volume)
open MergerInit (events windows events_length windows_length)
open MergerBands
namespace Bands

def rate := (MergerReplace.allowance ((MergerInit.Machine.rate+3)*8+MergerInit.Sweep.rate*9+
  (MergerInit.Selection.rate+2)*16+81*Renew.localRate+300)).val

private theorem clock (a b c d x y z u v k : ℕ) (ge : 1 ≤ k) (l : x+y ≤ 8*k)
    (m : z ≤ 8*k) (total : u ≤ 16*k) (size : v ≤ 80*k)
    (gate stage cut r : ℕ)
    (h : gate = (a+3)*(x+y)+14+1+(21*z+13))
    (j : stage = gate+8+1+(b*(1+x+y)+8+1+((c+2)*u+13+8)))
    (l' : cut = (v+1)*d+10)
    (e' : (a+3)*8+b*9+(c+2)*16+81*d+300 ≤ r) :
    stage+1+cut ≤ r*k := by
  subst stage gate cut
  apply le_trans _ (Nat.mul_le_mul_right k e')
  have q := Nat.mul_le_mul_left (a+3) l
  have r := Nat.mul_le_mul_left b (show 1+x+y ≤ 9*k by omega)
  have t := Nat.mul_le_mul_left (c+2) total
  have e := Nat.mul_le_mul_right d (show v+1 ≤ 81*k by omega)
  rw [Nat.mul_right_comm] at e
  rw [← Nat.mul_assoc] at q r t
  simp only [Nat.add_mul] at q t e ⊢
  omega

private theorem smallBounds (I : Inputs) (b : Bool) (legal : I.Legal) :
    space I b + 4*(window I b).size ≤ 400*volume I ∧
    1 ≤ volume I ∧ n I b+n I (!b) ≤ 8*volume I ∧ (events I b).length ≤ 8*volume I ∧
    count I b ≤ 16*volume I ∧ (window I b).size ≤ 80*volume I := by
  have src_ := lengths I b
  have es := events_length I b
  have marker : (MergerInit.Ray.stream I b).length ≤ n I b := MergerInit.Sweep.length_markers ..
  have total : count I b ≤ 16*volume I := by
    have := windows_length (events I b)
    unfold count volume;omega
  have size : (window I b).size ≤ 80*volume I := by
    have le := (plan_realized legal).2
    cases b
    · exact (Nat.le_add_right ..).trans le
    exact (Nat.le_add_left ..).trans le
  have ge : 1 ≤ volume I := by unfold volume;omega
  have l : n I b+n I (!b) ≤ 8*volume I := by unfold volume;omega
  have m : (events I b).length ≤ 8*volume I := by unfold volume;omega
  exact ⟨by unfold space;omega,ge,l,m,total,size⟩

private theorem gateEq (I : Inputs) (b : Bool) : gateTime I b =
  (MergerInit.Machine.rate+3)*(n I b+n I (!b))+14+1+(21*(events I b).length+13) := rfl

private theorem stageEq (I : Inputs) (b : Bool) : stageTime I b = gateTime I b + 8 + 1 +
  (MergerInit.Sweep.rate*(1+n I b+n I (!b))+8+1+((MergerInit.Selection.rate+2)*count I b+13+8)) := rfl

private theorem cutEq (I : Inputs) (b : Bool) : cutTime I b = ((window I b).size+1)*Renew.localRate+10 := rfl

theorem workBound (I : Inputs) (b : Bool) (legal : I.Legal) :
    stageTime I b + 1 + cutTime I b ≤ rate * volume I :=
  let sm := smallBounds I b legal
  clock MergerInit.Machine.rate MergerInit.Sweep.rate MergerInit.Selection.rate
    Renew.localRate (n I b) (n I (!b)) (events I b).length (count I b) (window I b).size
    (volume I) sm.2.1 sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1 sm.2.2.2.2.2
    (gateTime I b) (stageTime I b) (cutTime I b) rate (gateEq I b) (stageEq I b) (cutEq I b) (MergerReplace.allowance _).property

theorem linear {s : Bank} {I : Inputs} (legal : I.Legal) (input : InputsAt I s) (b : Bool) :
    ∃ t, (generate b).Runs s t (rate*volume I) (s.size+400*volume I) ∧
      Generated I b s.heap t ∧ Keeps s t 9 := by
  obtain ⟨t,go,out,keep⟩ := generate_runs legal input b
  have size := (smallBounds I b legal).1
  have time := workBound I b legal
  exact ⟨t,go.mono time (by omega),out,keep⟩

def cycle (b : Bool) : Code := .seq (pin 8) (generate b) release

theorem cycle_runs {s : Bank} {I : Inputs} (legal : I.Legal) (input : InputsAt I s) (b : Bool) :
    ∃ t, (cycle b).Runs s t ((rate+2843)*volume I) (s.size+400*volume I) ∧
      t.heap = s.heap ∧ Keeps s t 9 := by
  obtain ⟨y,go,out,keep⟩ := linear legal input b
  obtain ⟨t,k,run,hp,saved,cost⟩ := out.release_runs
  have sz := go.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  change k + 7*s.size ≤ _ at cost
  exact ⟨t,(Routine.seq_runs _ go run).mono (by rw [Nat.add_mul];omega) (max_le le_rfl sz),
    hp,fun i hi => (saved i).trans (keep i hi)⟩

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
