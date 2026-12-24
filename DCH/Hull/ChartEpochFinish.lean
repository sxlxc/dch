module

public import DCH.Hull.ChartEpochFunds
import Mathlib.Tactic

/-! Identify the result of the clock branch with the precise functional
epoch successor, in both the retained and rebuilt cases. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : Stages S K}

namespace Fixed

theorem rebuild_at (fixed : Fixed U A P) {j} {a : S j} {cr} (s : Memory K 6)
    {own frame : Rows 6} (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (ready : Ready A P a cr ⟨s.extra,own⟩) (big : 256≤j)
    (n : ℕ) (enough : U.count a≤n) (edge : n=2^(j+1)) :
    P.Call A P.rebuild j cr s frame (U.rebuild a big n enough edge)
      (P.load*loadSize j) (fun _ _ => True) := by
  subst n
  exact fixed.rebuild s union dis ready big enough

theorem finish_clock {a : U.Store} {v : S a.exponent}
    (asc : U.count v=U.count a.data+1) {w : Fin 2 → Word}
    (now : Boundary.Clock w (a.history+1) (Boundary.level a.history a.exponent)) :
    let b := (EpochUpdates.finish a v asc).ret
    Boundary.Clock w b.history b.exponent := by
  by_cases edge : a.history+1=2^(a.exponent+1)
  · rw [Boundary.level,ite_eq_left edge] at now
    simp only [EpochUpdates.finish,dite_eq_left edge]
    exact now
  · rw [Boundary.level,ite_eq_right edge] at now
    simp only [EpochUpdates.finish,dite_eq_right edge]
    exact now

def Result (A : View S) (P : Stages S K) (a : U.Store)
    (x : ℕ) (frame : Rows 6) (b : TimeM ℕ U.Store) (v : Memory K 6) (k : ℕ) : Prop :=
  ∃ owned y, v.heap=owned ∪ frame ∧ owned.Disjoint frame ∧
    Ready A P b.ret.data y ⟨v.extra,owned⟩ ∧
    k+(y+P.bank b.ret.exponent b.ret.history) ≤
      x+P.multiplier*b.time+P.bank a.exponent (a.history+1)

theorem finish_runs (fixed : Fixed U A P) {s : Wide K} {a : U.Store}
    {t : Memory K 6} {own frame : Rows 6} {v : S a.exponent} {work x : ℕ}
    (old : Boundary.Clock (counts s) a.history a.exponent)
    (inserted : P.add.Runs (narrow s) t work (P.room a.exponent+frame.keys.card))
    (union : t.heap=own ∪ frame) (dis : own.Disjoint frame)
    (ready : Ready A P v x ⟨t.extra,own⟩) (asc : U.count v=U.count a.data+1) :
    let b := EpochUpdates.finish a v asc
    ∃ z after y k, (Boundary.roll P.add P.rebuild).Runs s z (work+12+k)
        (P.room a.exponent+frame.keys.card) ∧
      z.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Boundary.Clock (counts z) b.ret.history b.ret.exponent ∧
      Ready A P b.ret.data y ⟨retained z,after⟩ ∧
      k+(y+P.bank b.ret.exponent b.ret.history) ≤
        x+P.multiplier*b.time+P.bank a.exponent (a.history+1) := by
  let b := EpochUpdates.finish a v asc
  have retain : a.history+1≠2^(a.exponent+1) → Result A P a x frame b t 0 := by
    intro no
    simp only [b,EpochUpdates.finish,dite_eq_right no]
    exact ⟨own,x,union,dis,ready,by dsimp only;omega⟩
  have rebuild : a.history+1=2^(a.exponent+1) →
      ∀ u : Memory K 6, u.extra=t.extra → u.heap=t.heap →
      ∃ z k, P.rebuild.Runs u z k (P.room a.exponent+frame.keys.card) ∧
        Result A P a x frame b z k := by
    intro edge u regs heap
    have enough : U.count v≤a.history+1 := by rw [asc];exact Nat.succ_le_succ a.fits
    obtain ⟨z,after,y,k,run,away,free,stored,cost,_⟩ :=
      fixed.rebuild_at u (heap.trans union) dis
        (show Ready A P v x ⟨u.extra,own⟩ by rw [regs];exact ready) a.large _ enough edge
    have price := P.released a.large edge cost
    refine ⟨z,k,run,?_⟩
    simp only [b,EpochUpdates.finish,dite_eq_left edge]
    refine ⟨after,y,away,free,stored,?_⟩
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨z,u,k,run,heap,private_,clock,after,y,same,disjoint,stored,price⟩ :=
    Boundary.runs old inserted (Result A P a x frame b) retain rebuild
  refine ⟨z,after,y,k,run,heap.trans same,disjoint,finish_clock asc clock,?_,price⟩
  rw [private_]
  exact stored

end Fixed
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
