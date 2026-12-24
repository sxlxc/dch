module
public import DCH.Unified.Merger.DisjointCore.BuildTree
public import DCH.Unified.Merger.DisjointCore.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open MergerReplace (unitPrice oracleCost potential factor allowance)
open SplitterFast (fastSplitter)
open TieBookWrapper (volume)

def InitialTrees (x : Data) :=
  ∀ s ∈ x.both, siteReserve s ≤ treeRate*(1+s.inner.length)

theorem initial_reserve {x : Data} (trees : InitialTrees x) :
    x.reserve ≤ treeRate*slots x.both := by
  have sum (ss : List SiteData) (ok : ∀ s ∈ ss, siteReserve s ≤ treeRate*(1+s.inner.length)) :
      archiveReserve ss ≤ treeRate*slots ss := by
    induction ss with
    | nil => simp [slots,archiveReserve]
    | cons s ss ih =>
      have step : slots (s::ss) = 1+s.inner.length+slots ss := by
        simp only [slots,List.length_cons,List.map_cons,List.sum_cons];omega
      rw [step,Nat.mul_add]
      exact Nat.add_le_add (ok s List.mem_cons_self) (ih (fun q m => ok q (.tail _ m)))
  simpa [Data.reserve,Data.both,archiveReserve] using sum x.both trees

def initUnit := 1 + fastSplitter.C + unitPrice + (1+oracleCost)*treeRate

private theorem price_sum {n k a b tree work res credit : ℕ}
    (wk : work ≤ 2048*(1+k+a+(1+b)*tree)*n)
    (cr : credit ≤ 41*n) (rs : res ≤ tree*(256*n)) :
    work + ((1+a)*credit + (1+b)*res) ≤ 4096*(1+k+a+(1+b)*tree)*n := by
  have fee := Nat.mul_le_mul_left (1+a) cr
  have mult := Nat.mul_le_mul_left (1+b) rs
  have norm : (1+b)*(tree*(256*n)) = 256*((1+b)*tree*n) := by ring
  rw [norm] at mult
  rw [← Nat.mul_assoc, Nat.mul_comm (1+a) 41,Nat.mul_assoc] at fee
  simp only [Nat.mul_assoc 2048,Nat.mul_assoc 4096,Nat.add_mul (1+k+a),
    Nat.add_mul (1+k),Nat.add_mul 1, Nat.one_mul] at wk fee mult ⊢
  omega

theorem initial_price {x : Data} {I : Inputs} {u : Point → ℕ} {w : ℕ}
    (l : Logical x I ∅ u) (trees : InitialTrees x)
    (limit : w ≤ 2048*initUnit*volume I) :
    w + MergerCharges.priced extra_core I x.selected x.reserve ≤ C_core*volume I := by
  have cost := CertRefine.credit_le I x.selected factor
  have fees := (initial_reserve trees).trans (Nat.mul_le_mul_left _ l.capacity)
  have cap : 4096*initUnit ≤ initRate := by
    rw [initRate,initUnit]
    exact Subtype.property (allowance _)
  have cr : CertRefine.credit I x.selected factor ≤ 41*volume I :=
    cost.trans (by unfold factor volume;omega)
  have paid := price_sum (n:=volume I) (k:=fastSplitter.C) (a:=unitPrice) (b:=oracleCost) (tree:=treeRate)
    limit cr fees
  have total := paid.trans (Nat.mul_le_mul_right _ cap)
  apply priced_init
  rw [potential]
  exact total

end DCH.Unified.Merger.DisjointCore
