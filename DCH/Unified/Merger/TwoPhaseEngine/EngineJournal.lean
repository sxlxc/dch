module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineRates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open MergerCharges
namespace Journal

def cap := max (max (batch openRate) Mixed.price) (max (batch buildRate) Refine.opFee)

private theorem frame {x y : ℕ} {ops : Ops} (h : TreeBill.Trace x y ops) (z : ℕ) :
    TreeBill.Trace (x+z) (y+z) ops := by
  induction h with
  | nil => exact .nil _
  | cons hd _ ih => exact .cons (hd.frame z) ih

private theorem append {x y z : ℕ} {ops more : Ops} (h : TreeBill.Trace x y ops)
    (r : TreeBill.Trace y z more) : TreeBill.Trace x z (ops ++ more) := by
  induction h with
  | nil => exact r
  | cons hd _ ih => exact .cons hd (ih r)

/-- Opening and building pay a fixed rate per unit. Each other entry
is a turn of one of the two physical loops. -/
def Paid (old rest front work a b fuel cleanup : ℕ) (xs : List SiteData)
    (res : Phase.Queue) (edit : List SiteData) (ops : Ops) :=
  ∃ log : Ops, TreeBill.Trace old (archiveReserve edit + (archiveReserve res.done + rest)) log ∧
    (∀ op ∈ log, op.2 ≤ cap) ∧
    log.length ≤ a + b + 2 + 5*xs.length + 10*res.picked + ops.length ∧
    front + work ≤ (log.map Prod.fst).sum + C_slice*(res.tested + fuel) +
      Refine.fixedCost*ops.length + cleanup + 5

theorem combine {old rest front a b u v fuel cleanup k i n : ℕ} {xs ys edit : List SiteData}
    {res : Phase.Queue} {ops : Ops} (le : i ≤ k)
    (pre : front + (k-i) + (archiveReserve xs + rest) ≤ old + a)
    (openBound : a ≤ openRate*u) (buildBound : b ≤ buildRate*v)
    (first : Mixed.Ledger xs res i)
    (second : TreeBill.Trace (archiveReserve ys) (archiveReserve edit) ops)
    (fees : ∀ op ∈ ops, op.2 = Refine.opFee)
    (setup : ∃ build ≤ n, build + archiveReserve ys ≤ b ∧
      n - build ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length + C_slice*fuel + 2) :
    Paid old rest front (k+1+(n+1+cleanup)) u v fuel cleanup xs res edit ops := by
  obtain ⟨entries,tr,price,count,cost⟩ := first.paid
  obtain ⟨build,small,deposit,run⟩ := setup
  let acc := archiveReserve res.done + rest
  have reserve : build + (archiveReserve ys + acc) ≤ acc + buildRate*v := by omega
  obtain ⟨start,left,unit₁,len₁,sum₁⟩ := installments (pre.trans (Nat.add_le_add_left openBound _))
  obtain ⟨finish,right,unit₂,len₂,sum₂⟩ := installments reserve
  refine ⟨_,append left (append (frame tr rest) (append right (frame second acc))),?_,?_,?_⟩
  · intro op m
    simp only [List.mem_append] at m
    rcases m with h|h|h|h
    · rw [unit₁ op h];exact le_max_of_le_left (le_max_left ..)
    · rw [price op h];exact le_max_of_le_left (le_max_right ..)
    · rw [unit₂ op h];exact le_max_of_le_right (le_max_left ..)
    rw [fees op h];exact le_max_of_le_right (le_max_right ..)
  · simp only [List.length_append,len₁,len₂]
    omega
  simp only [List.map_append,List.sum_append,sum₁,sum₂,Nat.mul_add]
  omega

end Journal

end DCH.Unified.Merger.TwoPhaseEngine
