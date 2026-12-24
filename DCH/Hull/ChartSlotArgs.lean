module

public import DCH.Hull.ChartSlotRename
import Mathlib.Tactic

/-! Clear the scratch registers at the call boundary. Only the two
input handles participate in the native call. In particular, a
stale caller pointer cannot affect the choice of a new address. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame
open Merger.Physical.BridgeCode (Script Atom assign)
open scoped Classical

variable {s : Host 16} {H : Rows 9} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {v w : Word} {R : ℕ}

def clears : List (Fin R) → Script (R+2) 6
  | [] => .skip
  | r::rs => .seq (assign (.clear (reg r))) (clears rs)

theorem clear_runs (rs : List (Fin R)) (s : Host R) (guard_ : Index R) :
    ∃t,((clears rs).code guard_).Runs s t (2*rs.length) s.size ∧ t.heap=s.heap ∧
      t.reg head=s.reg head ∧ ∀i,t.reg (reg i)=if i∈rs then .nil else s.reg (reg i) := by
  induction rs generalizing s with
  | nil => exact ⟨s,Routine.skip_runs s,rfl,rfl,by simp⟩
  | cons r rs ih =>
    let u := s.put (reg r) .nil
    obtain ⟨t,rest,heap,link,ports⟩ := ih u
    have ev : (assign (.clear (reg r)) : Script (R+2) 6).exec s=some u := rfl
    refine ⟨t,(Routine.seq_runs guard_ ((assign (.clear (reg r))).sound guard_ ev).1 rest).mono
      (by change 1+1+2*rs.length≤_;rw [List.length_cons];omega) (max_le le_rfl le_rfl),
      heap,link.trans ?_,?_⟩
    · simp [u,Store.put,Function.update_of_ne (head_ne _).symm]
    · intro i;rw [ports];by_cases eq : i=r
      · subst i;simp [u,Store.put]
      · simp [u,Store.put,eq,Function.update_of_ne (reg_inj.ne eq)]

def args : List Reg := [0,1,2,3,4,5,6,7,8,9,10,11,13,14]

theorem root_live (q : Root d H S w) : Live H w := by
  intro i hi
  obtain ⟨r,rd,_⟩ := Option.map_eq_some_iff.mp q.count
  have same := Word.ptr.inj (q.handle.symm.trans hi)
  exact same ▸ Finmap.mem_of_lookup_eq_some rd

theorem args_runs (s : Host 16) (closed : Closed H)
    (q : Root d H S w) (u : Root d H T v)
    (lhs : s.reg (reg 12)=w) (rhs : s.reg (reg 15)=v) :
    ∃t,((clears args).code 0).Runs s t 28 s.size ∧ t.heap=s.heap ∧ t.reg head=s.reg head ∧
      t.reg (reg 12)=w ∧ t.reg (reg 15)=v ∧ Opened H (t.reg ∘ reg) := by
  obtain ⟨t,run,heap,top,ports⟩ := clear_runs args s 0
  have atL : t.reg (reg 12)=w := (ports 12).trans lhs
  have atR : t.reg (reg 15)=v := (ports 15).trans rhs
  refine ⟨t,run,heap,top,atL,atR,closed,?_⟩
  intro i
  rcases (show i=12 ∨ i=15 ∨ i∈args from by fin_cases i <;> decide) with rfl|rfl|mem
  · rw [Function.comp_apply,atL];exact root_live q
  · rw [Function.comp_apply,atR];exact root_live u
  · rw [Function.comp_apply,ports,ite_eq_left mem];simp [Live]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
