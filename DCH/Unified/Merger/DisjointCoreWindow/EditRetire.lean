module
public import DCH.Unified.Merger.DisjointCoreWindow.StationaryQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue RetireQueue
open DCH.JoinDelete.Physical (Directory)

/-- Read the winner's lane before the edit can delete its locator. -/
def dispatchEdit (P : Bool → Routine R_win 10) : Routine R_win 10 :=
  .seq (win 8) (rRead (win 0) 4 (win 6))
    (.seq (win 8) (rConst 0 (win 7)) (ifEq (win 6) (win 7) (P false) (P true)))

def editRetireRoutine (flip : Bool) : Routine R_win 10 :=
  dispatchEdit fun b => .seq (win 8) (editSidesRoutine flip) (stage b)

variable {D : Directory} {s : Store R_win 10} {r cost : ℕ} {I J : Inputs}
  {K G : Finset Point} {u : Name} {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap}

theorem dispatchEdit_runs {P : Bool → Routine R_win 10} {post : Store R_win 10 → ℕ → Prop}
    {peak : ℕ} (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (go : ∀ q : Store R_win 10, q.heap = s.heap → (mainBank q).reg 0 = (mainBank s).reg 0 →
      (mainBank q).reg 1 = (mainBank s).reg 1 → (mainBank q).reg 9 = (mainBank s).reg 9 →
      ∃ t w, (P b).Runs q t w peak ∧ post t w) :
    ∃ t w, (dispatchEdit P).Runs s t (w+5) peak ∧ post t w := by
  obtain ⟨row,lk,_,bit⟩ := rep.locator_base p edit.pivot.1
  rw [edit.pivot.2.1] at bit
  let y := s.put (win 6) (row 4)
  let q := y.put (win 7) (.scalar 0)
  obtain ⟨t,w,run,out⟩ := go q rfl rfl rfl rfl
  have first := rRead_runs s (win 0) 4 (win 6) cur (part.read lk)
  have next := rConst_runs y 0 (win 7)
  have enough : s.size ≤ peak := run.input_size
  have test : q.reg (win 6) = q.reg (win 7) ↔ b = false := by
    change row 4 = .scalar 0 ↔ _
    cases b <;> simp [bit,TieBookWrapper.bit]
  have useBranch : (ifEq (win 6) (win 7) (P false) (P true)).Runs q t (w+1)
      (max q.size peak) := by
    cases b
    · exact ifEq_true (test.mpr rfl) run
    exact ifEq_false (mt test.mp (by decide)) run
  exact ⟨_,_,(Routine.seq_runs (win 8) first (Routine.seq_runs (win 8) next useBranch)).mono
    (by omega) (max_le enough (max_le enough (max_le enough le_rfl))),out⟩

private theorem total {a d e n l r u z : ℕ} (balance : l + r + u + e = z) :
    a * (1+n) + 1 + (d + e + 39) + 5 + l + r + u ≤ z + (a + d + 46) * (1+n) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add d,Nat.mul_one]
  omega

/-- The reserve of the physically retired queue is spent exactly once.
The two exterior archives and the stationary queue retain their full credit. -/
theorem editRetireRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t w v y x data a lo hi zs u', (editRetireRoutine flip).Runs s t w
      (C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) ∧
      EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v y ∧
      (RetireQueue.stage b).Runs y t (fixedCost + archiveReserve (side zs b) + 39) y.size ∧
      Stationary x data r b a lo hi zs f v y t ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46) * (1+xs.length) := by
  let post := fun t w => ∃ v y x data a lo hi zs u',
    EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v y ∧
    (RetireQueue.stage b).Runs y t (fixedCost + archiveReserve (side zs b) + 39) y.size ∧
      Stationary x data r b a lo hi zs f v y t ∧
    w + 5 + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46) * (1+xs.length)
  obtain ⟨t,w,run,out⟩ := dispatchEdit_runs (post:=post)
    (P:=fun d => .seq (win 8) (editSidesRoutine flip) (stage d))
    (peak:=C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) rep edit part cur
    (by
      intro q hp pos pkt top
      obtain ⟨y,v,x,data,a,lo,hi,zs,u',one,first⟩ := editWindow_runs (s:=q) rep fixed edit
        (by rw [hp];exact part) (pos.trans cur) (top.trans root) (by rw [pkt];exact input)
      obtain ⟨t,two,last⟩ := stage_runs first
      refine ⟨t,_,(Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
        v,y,x,data,a,lo,hi,zs,u',first,two,last,?_⟩
      exact total (a:=C_edit) (d:=fixedCost) (n:=xs.length) last.balance)
  obtain ⟨_,_,_,_,_,_,_,_,_,first,two,last,bound⟩ := out
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,run,first,two,last,bound⟩

end DCH.Unified.Merger.DisjointCoreWindow
