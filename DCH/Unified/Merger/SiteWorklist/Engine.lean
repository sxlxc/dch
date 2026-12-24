module

public import DCH.Unified.Merger.SiteWorklist.Dynamic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def siteStepRoutine := Active.routine

theorem siteStepRoutine_runs {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys} {a b : Row}
    (st : Stacks base (view s) (x::xs) ys) (ds : Active.Descriptors base x a b)
    (pre : Active.Input d base valid x (Active.selected s x a b)) :
    ∃ t k, siteStepRoutine.Runs s t (21+1+(k+Active.decideStep.depth)) (s.size+room x+3) ∧
      Active.Output d base valid x xs ys ((view s).reg 34) t (Active.selected s x a b) k :=
  Active.routine_runs st ds pre

open Active
def refineWorklistRoutine := seq (embed (init.toRoutine 33)) Active.loop
def C_wl_sp := 16*spaceRate+3

theorem budget_le (owed : Word → Bool) (xs : List Site) : budget owed xs ≤ 5*mass xs := by
  have small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  induction xs with
  | nil => simp [budget,mass]
  | cons x xs ih =>
    change score owed x + budget owed xs ≤ 5*(weight x + mass xs)
    have := small (owed x.cell.leftBound)
    have := small (owed x.cell.rightBound)
    have := small x.cell.closed
    unfold score eligible weight;omega

variable {S T : Finset Point} {H : Finset Shortcut}
  {read : Decoder S T H} {owed : Word → Bool} {legal : Invariant}
  {s : Memory} {base : Rows 10} {xs : List Site}

/-- The input list is consumed completely. Register 34 holds the
archive in reverse emission order. Every new frame cell is a contact. -/
theorem refineWorklistRoutine_runs (laws : Discipline read owed legal)
    (rep : WorklistRep base ((view s).reg 32) xs s.heap) (ok : ∀ x ∈ xs, legal base x) :
    ∃ t f result work bill,
      refineWorklistRoutine.Runs s t work (s.size+C_wl_sp*(1+mass xs)) ∧
      (view t).reg 32 = .nil ∧ WorklistRep f ((view t).reg 34) result.reverse t.heap ∧
      History read base xs f result bill ∧
      (∃ n m v, Tally read owed base xs f result bill n m v) ∧
      work+rate*reserve result ≤ rate*reserve xs+bill+5 := by
  let u := ((view s).put 33 .nil).put 34 .nil
  have ini : (init.toRoutine 33).Runs (view s) u 3 s.size := (Step.sound _ _ rfl).1
  obtain ⟨m,go,em⟩ := embed_runs (s:=s) ini
  have st : Stacks base (view m) xs [] := by
    rw [em]
    exact ⟨by simp +decide [u,Store.put],base,by simp [u,Store.put];exact .nil,rep⟩
  obtain ⟨t,f,result,k,bill,run,steps,tally,⟨_,g,out,h⟩,paid⟩ := activeLoop_runs laws st ok
  generalize ptr : (view t).reg 32 = w at h
  generalize heap : (view t).heap = h' at h
  cases h
  rw [List.append_nil,← heap] at out
  have sub : base.keys ⊆ s.heap.keys :=
    fun _ a => Finmap.mem_keys.mpr (rep.sub (Finmap.mem_keys.mp a))
  have sz : base.keys.card ≤ s.size := Finset.card_le_card sub
  have v := Nat.mul_le_mul_left spaceRate (show mass xs+mass []+3*budget owed xs ≤
    16*mass xs by rw [show mass [] = 0 from rfl];have := budget_le owed xs;omega)
  rw [←Nat.mul_assoc,Nat.mul_comm spaceRate 16] at v
  refine ⟨t,f,result,_,bill,(Routine.seq_runs (bank 33) go run).mono le_rfl ?_,
    ptr,out,steps,tally,by omega⟩
  rw [capacity,C_wl_sp,Nat.mul_add (16*spaceRate+3) 1,Nat.mul_one,Nat.add_mul (16*spaceRate)]
  omega

end DCH.Unified.Merger.SiteWorklist
