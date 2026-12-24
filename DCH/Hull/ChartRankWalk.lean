module

public import DCH.Hull.ChartRankProbe
import Mathlib.Tactic

/-! The traversal visits exactly the full ranks and tests one more
header or the null terminator. It returns the cut and its predecessor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t u : Mem} {prev : Word} {bs : Buckets (Route h)}

theorem Preserved.trans (p : Preserved s t) (q : Preserved t u) : Preserved s u :=
  ⟨q.1.trans p.1,fun i hi ne => (q.2 i hi ne).trans (p.2 i hi ne)⟩

theorem walk_runs (tab : Table addr s.heap ids bs) (c : Cursor s g ids prev) :
    let n := (plan g bs).levels
    ∃t,walk.Runs s t (10*n+11) s.size ∧ Preserved s t ∧
      t.reg 10=front (ids.drop n) .nil ∧ t.reg 1=back (ids.take n) prev := by
  induction bs generalizing s prev ids with
  | nil =>
    cases tab
    exact ⟨_,c.empty,(Preserved.same s).put 0 _ (by decide),c.here,c.previous⟩
  | cons b bs ih =>
    cases tab with
    | @cons a _ ids _ head rest =>
      by_cases small : b.length+1<g
      · simp only [plan,ite_eq_left small]
        exact ⟨_,c.room head small,((Preserved.same s).put 2 _ (by decide)).put 0 _ (by decide),
          c.here,c.previous⟩
      · obtain ⟨ev,cur,keep⟩ := c.next head small
        let t := advanced s b.length a ids
        have tail : Table addr t.heap ids bs := rest
        obtain ⟨u,done_,safe,end_,last⟩ := ih tail cur
        have run := Routine.while_step c.yes (probe.sound 0 ev).1 done_
        simp only [plan,ite_eq_right small,List.drop_succ_cons,List.take_succ_cons,Arena.back_cons]
        refine ⟨u,run.mono ?_ (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),
          keep.trans safe,end_,last⟩
        change 8+2+(10*(plan g bs).levels+11)≤_
        omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
