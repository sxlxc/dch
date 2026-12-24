module
public import DCH.Unified.Merger.ColumnRay.Pick
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def splitCharge (w : Bool) := 6*sizeRate + 4*cmpFee w + 100
def locate (w : Bool) : Program :=
  .seq (port 27) (paddedCut w) (pickBoth.toRoutine (port 27))

variable {s t : StoreCol} {v : Window} {w : Bool} {q : Query} {phi p z k : ℕ} {o f a b : Rows}

theorem amortized {i j : ℕ} (le : i ≤ v.left.length) (re : j ≤ v.right.length)
    (bill : k + rate_col*(p+z) ≤ rate_col*phi + cost w i j) :
    k + 18 + reserve v.left.length p + reserve v.right.length z ≤
      reserve v.all.length phi + splitCharge w := by
  have credit := Nat.mul_le_mul_left sizeRate (SplitArray.split_credit v.left.length v.right.length)
  have a := Nat.mul_le_mul_left (seekFee w) ((Nat.log_mono_right (b:=2)
    (show min i j+2 ≤ v.small+2 by unfold Window.small;omega)).trans (log_room v.small))
  have b := Nat.mul_le_mul_left C_split ((Nat.log_mono_right (b:=2)
    (show min i j+1 ≤ v.small+2 by unfold Window.small;omega)).trans (log_room v.small))
  have rate : seekFee w + C_split ≤ sizeRate := by cases w <;> unfold sizeRate <;> omega
  have mul := Nat.mul_le_mul_right v.small.log2 rate
  rw [Nat.add_mul] at mul
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm sizeRate 3,
    Nat.mul_comm sizeRate 3] at credit
  rw [Nat.mul_add,Nat.mul_comm _ 2] at a b
  simp only [cost,toll,seekCost,Nat.mul_add,Nat.mul_one] at bill
  rw [reserve,reserve,reserve,Window.all,List.length_append,splitCharge]
  unfold Window.small at *
  omega

theorem Pair.keep (pair : Pair s v a b p z) (eq : bankRegs t = bankRegs s) :
    Pair t v a b p z := by unfold Pair;rw [eq];exact pair

theorem locate_runs (h : Input s v w q phi o f) :
    ∃ t a b p z k, (locate w).Runs s t k (splitPeak v f) ∧
      t.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧ (a ∪ b).Disjoint f ∧ Pair t v a b p z ∧
      (∀ i : Fin 32, 6 ≤ i.val → i.val < 16 → bankRegs t i = bankRegs s i) ∧
      (low t).reg 16 = .ptr v.l.addr ∧ (low t).reg 17 = .ptr v.r.addr ∧
      k + reserve v.left.length p + reserve v.right.length z ≤
        reserve v.all.length phi + splitCharge w := by
  obtain ⟨u,a,b,p,z,k,go,hp,ab,df,pair,keep,nil,i,j,le,re,bill⟩ := paddedCut_runs h
  obtain ⟨t,run,kt,l,r⟩ := pickBoth_runs pair hp ab nil
  refine ⟨_,_,_,_,_,_,(Routine.seq_runs _ go run).mono le_rfl (max_le le_rfl go.output_size),
    kt.heap.trans hp,ab,df,pair.keep kt.bank,fun d a b => (congrFun kt.bank d).trans (keep d a b),
    l,r,?_⟩
  have := amortized (v:=v) le re bill
  omega

end DCH.Unified.Merger.ColumnRay.Exact
