module

public import DCH.Hull.ChartGrowthPrice
import Mathlib.Tactic

/-! The real deletion path, including the arithmetic density test and both branches. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

open Rebuild
namespace Editor
variable (P : Editor X K)

def double (K : ℕ) : Assignment ((9+K)+4) := .arithmetic .add (io 3) (io 3) (aux 0)
def dense (K : ℕ) : Comparison ((9+K)+4) := .less (io 4) (aux 0)
def check : Code K := .branch (dense K) (.skip _ _) P.reset
def delete : Code K :=
  .seq (io 0) (P.erase.bank 4) (.seq (io 0) ((double K).routine 6) P.check)

def doubled (t : Buffer K) (n : ℕ) := t.put (aux 0) (.scalar (2*n))

theorem test_runs (s : Buffer K) {n m : ℕ}
    (live : s.reg (io 3)=.scalar m) (hist : s.reg (io 4)=.scalar n) :
    ((double K).routine 6).Runs s (doubled s m) 1 s.size ∧
    (doubled s m).base=s.base ∧
    (dense K).target (doubled s m)=some (decide (n<2*m)) := by
  constructor
  · apply Assignment.runs
    simp [double,Assignment.eval,Arithmetic.eval,live,doubled,two_mul]
  constructor
  · simp only [doubled,Store.base,Store.put,Store.mk.injEq,and_true]
    funext i
    have ne : Fin.castAdd 4 i≠aux (K:=K) 0 := by
      intro eq
      have := congrArg Fin.val eq
      simp [aux] at this
      omega
    exact Function.update_of_ne ne ..
  · simp [dense,Comparison.target,doubled,Store.put,Function.update_of_ne (sep _ _),hist]
    norm_cast

theorem delete_runs (s : Buffer K) (e : Epoch) {B owned frame v}
    (heap : s.heap=owned ∪ frame) (apart : owned.Disjoint frame)
    (rep : P.state B e.history v ⟨s.base.extra,owned⟩) (count : B.card=e.live)
    (p : Point) (mem : p∈B) (arg : Argument s.base p) :
    ∃ t data credit work, P.delete.Runs s t work (P.rate*(1+B.card)+frame.keys.card) ∧
      t.heap=data ∪ frame ∧ data.Disjoint frame ∧
      P.state (B.erase p) e.delete.history credit ⟨t.base.extra,data⟩ ∧
      work+P.balance e.delete credit ≤ P.balance e v+P.rate*logBudget e.live := by
  obtain ⟨a,h,c,k,rem_,eq,dis,post,pay,live,hist,spine⟩ := P.remove s.base heap apart rep p mem arg
  let b := a.extend s.extra
  have op := P.erase.bank_runs s.extra rem_
  rw [Store.extend_base] at op
  have pos : 0<e.live := count ▸ Finset.card_pos.mpr ⟨p,mem⟩
  let m := (B.erase p).card
  have small : m=e.live-1 := (Finset.card_erase_of_mem mem).trans (congrArg (·-1) count)
  have l : b.reg (io 3)=.scalar m := by simpa [b,io,Arena.port,Store.extend] using live
  have r : b.reg (io 4)=.scalar e.history := by simpa [b,io,Arena.port,Store.extend] using hist
  obtain ⟨test,same,branch⟩ := test_runs b l r
  let z := doubled b m
  have base : z.base=a := same.trans (Store.base_extend ..)
  have cap := P.peak e
  have sz : b.size≤P.C*(1+e.history)+frame.keys.card := rem_.output_size
  have zsize : z.size=b.size := rfl
  rw [count]
  by_cases due : e.rebuildDue
  · have low : 2*m≤e.history := by rw [small];exact due
    have no : (dense K).target z=some false := by simpa only [decide_eq_false (not_lt.mpr low)] using branch
    have ret : Retire h z.base (B.erase p) := by rw [base];exact spine low
    obtain ⟨t,data,credit,w,go,img,sep_,valid,paid⟩ :=
      P.reset_runs z (show z.heap=h ∪ frame from eq) dis
        (show z.reg (io 3)=.scalar m from (Function.update_of_ne (sep _ _) ..).trans l) ret
    have jump := Routine.branch_runs (P:=Routine.skip _ _) (Q:=P.reset) no go
    have run := Routine.seq_runs (io 0) op (Routine.seq_runs (io 0) test jump)
    have mcap := Nat.mul_le_mul_left P.C (Nat.add_le_add_left (show m≤e.live by omega) 1)
    have rows : h.keys.card≤P.C*(1+e.history) := P.size post
    have worth := P.reset_price e pos due rows
    have amount : (B.erase p).card=e.live-1 := small
    rw [←amount] at worth
    refine ⟨t,data,credit,k+1+(1+1+(w+1)),run.mono le_rfl ?_,img,sep_,?_,
      P.price_erase e pos pay ?_⟩
    · change max _ (max b.size (max z.size (P.C*(1+m)+z.size)))≤_
      omega
    · simpa only [Epoch.delete,dite_eq_left due,←amount] using valid
    · omega
  · have high : e.history<2*m := by rw [small];exact lt_of_not_ge due
    have yes : (dense K).target z=some true := by simpa only [decide_eq_true high] using branch
    have jump := Routine.branch_runs (P:=Routine.skip _ _) (Q:=P.reset) yes (Routine.skip_runs z)
    have run := Routine.seq_runs (io 0) op (Routine.seq_runs (io 0) test jump)
    refine ⟨z,h,c,k+1+(1+1+(0+1)),run.mono le_rfl ?_,eq,dis,?_,P.price_erase e pos pay ?_⟩
    · omega
    · rw [base];simpa only [Epoch.delete,dite_eq_right due] using post
    · unfold allowance;omega

end Editor

end DCH.Primal.Physical.ChartIndex.Growth
