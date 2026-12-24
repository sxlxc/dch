module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorHop
import Mathlib.Tactic

/-! Read both enclosing locators from the two endpoint pointers. Registers
three through five are scratch. Register zero holds the opened queue and is
preserved throughout. At a lane end the routine keeps its current pointer. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Cursor
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap)
open PerturbCmp Overlay PhysMergerStep DisjointCoreTwoPhase
open FingerTree24Mut (Step)
open scoped Classical

def locReg (east : Bool) : Fin 6 := if east then 2 else 1

/-- Inspect the neighbor's cut link before choosing an ordinary step or a
step through a guard. The guard points to a cache, whose backlink is the
locator. Neither the step nor its control flow uses geometric witnesses. -/
def hopStep (east : Bool) : Step 6 10 :=
  .seq (.clear 5) (.seq (.read (locReg east) (if east then 1 else 3) 3)
    (.ifEq 3 5 .skip
      (.seq (.read 3 7 4)
        (.ifEq 4 5 (.copy 3 (locReg east))
          (.seq (.const 1 3)
            (.seq (.ifEq 3 4 (.read (locReg east) 7 4) .skip)
              (.seq (.read 4 (if east then 9 else 8) 4) (.read 4 6 (locReg east)))))))))

def march (east : Bool) : ℕ → Routine 6 10
  | 0 => Routine.skip 6 10
  | n + 1 => .seq 5 ((hopStep east).toRoutine 5) (march east n)

def outward : Routine 6 10 := .seq 5 (march false 17) (march true 17)

variable {s : Store 6 10} {v w : Loc} {east : Bool} {n : ℕ} {h : Heap}

theorem hopStep_exec (ptr : s.reg (locReg east) = .ptr v.addr)
    (go : Hop s.heap east v w) :
    ∃ t, (hopStep east).exec s = some t ∧ t.heap = s.heap ∧
      t.reg (locReg east) = .ptr w.addr ∧
      ∀ j : Fin 6, j < 3 → j ≠ locReg east → t.reg j = s.reg j := by
  have ne : locReg east ≠ 5 := by cases east <;> decide
  obtain ⟨row,rd,⟨nil,rfl⟩|⟨j,r,adj,lk,⟨uncovered,eq⟩|⟨i,cut,k,cache,cv,cu,gd,ca,bk⟩⟩⟩ := go
  · refine ⟨(s.put 5 .nil).put 3 .nil,?_,rfl,?_,?_⟩
    · simp [hopStep,Step.exec,Store.put,ne,ptr,rd,nil]
    · have other : locReg east ≠ 3 := by cases east <;> decide
      simp [Store.put,other,ne,ptr]
    · intro j hj _
      simp [Store.put,show j ≠ 3 by omega,show j ≠ 5 by omega]
  · refine ⟨(((s.put 5 .nil).put 3 (.ptr j)).put 4 .nil).put (locReg east) (.ptr j),
      ?_,rfl,?_,?_⟩
    · simp [hopStep,Step.exec,Store.put,ne,ptr,rd,adj,lk,uncovered]
    · simp [Store.put,eq]
    · intro a ha diff
      simp [Store.put,diff,show a ≠ 3 by omega,show a ≠ 4 by omega,show a ≠ 5 by omega]
  · let mid := (((s.put 5 .nil).put 3 (.ptr j)).put 4 (r 7)).put 3 (.scalar 1)
    refine ⟨((mid.put 4 (.ptr i)).put 4 (.ptr k)).put
      (locReg east) (.ptr w.addr),?_,rfl,?_,?_⟩
    · have n3 : locReg east ≠ 3 := by cases east <;> decide
      have n4 : locReg east ≠ 4 := by cases east <;> decide
      rcases cv with cv|⟨cv,cur⟩
      · simp [hopStep,Step.exec,Store.put,ne,ptr,rd,adj,lk,cv,cu,gd,ca,bk,mid]
      simp [hopStep,Step.exec,Store.put,ne,n3,n4,ptr,rd,adj,lk,cv,cur,cu,gd,ca,bk,mid]
    · simp [Store.put]
    · intro a ha diff
      simp [mid,Store.put,diff,show a ≠ 3 by omega,show a ≠ 4 by omega,show a ≠ 5 by omega]

theorem march_runs (ptr : s.reg (locReg east) = .ptr v.addr)
    (go : Walk h east n v w) (heap : s.heap = h) :
    ∃ t, (march east n).Runs s t (17*n) s.size ∧ t.heap = s.heap ∧
      t.reg (locReg east) = .ptr w.addr ∧
      ∀ j : Fin 6, j < 3 → j ≠ locReg east → t.reg j = s.reg j := by
  induction go generalizing s with
  | nil => exact ⟨s,Routine.skip_runs s,rfl,ptr,fun _ _ _ => rfl⟩
  | @cons v w z n first _ ih =>
    rw [←heap] at first
    obtain ⟨u,run,mem,atW,keep⟩ := hopStep_exec ptr first
    have one : ((hopStep east).toRoutine 5).Runs s u 16 s.size :=
      ((hopStep east).sound 5 run).1
    obtain ⟨t,rest,eq,atZ,safe⟩ := ih atW (mem.trans heap)
    refine ⟨t,?_,eq.trans mem,atZ,fun j hj ne => (safe j hj ne).trans (keep j hj ne)⟩
    exact (Routine.seq_runs 5 one rest).mono (by omega) (max_le le_rfl one.output_size)

/-- The fixed bound counts both walks, including the control transfers
between hops and between directions. The routine uses no heap workspace. -/
theorem outward_runs {lo hi west east : Loc}
    (left : s.reg 1 = .ptr lo.addr) (right : s.reg 2 = .ptr hi.addr)
    (w : Walk s.heap false 17 lo west) (e : Walk s.heap true 17 hi east) :
    ∃ t, outward.Runs s t 579 s.size ∧ t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧
      t.reg 1 = .ptr west.addr ∧ t.reg 2 = .ptr east.addr := by
  obtain ⟨u,first,mem,atW,keep⟩ := march_runs (s:=s) (east:=false) left w rfl
  have next : u.reg 2 = .ptr hi.addr := (keep 2 (by decide) (by decide)).trans right
  obtain ⟨t,last,eq,atE,safe⟩ := march_runs (s:=u) (east:=true) next e mem
  exact ⟨t,(Routine.seq_runs 5 first last).mono le_rfl (max_le le_rfl first.output_size),
    eq.trans mem,(safe 0 (by decide) (by decide)).trans (keep 0 (by decide) (by decide)),
    (safe 1 (by decide) (by decide)).trans atW,atE⟩

end DCH.Unified.Merger.TwoPhaseEngine.Cursor
