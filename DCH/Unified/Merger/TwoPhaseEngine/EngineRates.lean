module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineBanks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open MergerCharges Fusion
namespace Journal

abbrev Ops := List (ℕ × ℕ)
def batch (n : ℕ) := (1 + MergerReplace.oracleCost) * n

/-- Subdivide a setup charge into bounded installments, retaining the
entire work and both reserve endpoints. No probe entry is subdivided. -/
theorem installments {p q w c n : ℕ} (cost : w + q ≤ p + c*n) :
    ∃ log : Ops, TreeBill.Trace p q log ∧ (∀ op ∈ log, op.2 = batch c) ∧
      log.length = n+1 ∧ (log.map Prod.fst).sum = w := by
  induction n generalizing p w with
  | zero =>
    refine ⟨_,.cons (TreeBill.weighted (b:=c) (p:=p) (q:=q) (w:=w) ?_) (.nil _),?_,rfl,by simp⟩
    · rw [Nat.mul_zero] at cost;omega
    simp [batch]
  | succ n ih =>
    rw [Nat.mul_succ] at cost
    let u := min w (p+c)
    let r := min q (p+c-u)
    have small : u + r ≤ p + c := by unfold r u;omega
    have more : w-u + q ≤ r + c*n := by unfold r u;omega
    obtain ⟨l,trace,fee,len,total⟩ := ih more
    refine ⟨_,.cons (TreeBill.weighted small) trace,?_,by simp [len],?_⟩
    · intro op m
      rcases List.mem_cons.mp m with rfl|h
      · rfl
      exact fee op h
    rw [List.map_cons,List.sum_cons,total]
    exact Nat.add_sub_of_le (min_le_left ..)

def rate (x y a z : ℕ) := x+y*a+4969+3*z
def openRate := rate SpineFront.C_front rate_sp SplitterFast.K_step
  (TaggedBuild.rate+C_col_free)
def buildRate := 394 + treeRate + 17 + 58 + 22 + Second.bandRate + 33
def volume (ys : List SiteData) := ys.length + (ys.map fun y => y.inner.length).sum

private theorem affine (x y a z n m : ℕ) :
    x*(1+n) + y*(a*m) + (4969 + z*(3+n)) ≤ rate x y a z*(1+n+m) := by
  simp only [rate,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm z 3]
  omega

theorem open_cost (n m : ℕ) :
    SpineFront.C_front*(1+n) + Opening.surcharge m +
      (4969 + (TaggedBuild.rate+C_col_free)*(3+n)) ≤ openRate*(1+n+m) := by
  exact affine SpineFront.C_front rate_sp SplitterFast.K_step (TaggedBuild.rate+C_col_free) n m

private theorem size_cost (ys : List SiteData) : buildCost ys ≤ (treeRate+17+58)*volume ys := by
  induction ys with
  | nil => simp [buildCost,volume]
  | cons y ys ih =>
    simp only [buildCost,volume,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.mul_one] at ih ⊢
    omega

theorem build_cost (n : ℕ) (ys : List SiteData) :
    Second.setup n ys ≤ buildRate*(1+n+volume ys) := by
  have size := size_cost ys
  simp only [Second.setup,Second.work,List.length_reverse,List.map_reverse,List.sum_reverse,
    buildRate,volume,Nat.mul_add,Nat.add_mul,Nat.mul_one] at size ⊢
  omega

end Journal

end DCH.Unified.Merger.TwoPhaseEngine
