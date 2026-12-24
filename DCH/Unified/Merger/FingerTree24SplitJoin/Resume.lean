module

public import DCH.Unified.Merger.FingerTree24SplitJoin.BranchSize
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def resumeSide (right : Bool) := Routine.seq gReg prepareSide (finishSide right)
def resumeCost := reinsertCost + 5 + sideCost * 4

def resumeRim : Code :=
  Routine.branch (.equal (lo reg4) (lo rNull)) (resumeSide false) (resumeSide true)

theorem resumeCharge {w k p q z h n : ℕ} (v : NTree h)
    (prep : w + C_pot_split * q ≤ C_pot_split * p + reinsertCost + 4)
    (tail : k + C_pot_split * z ≤ C_pot_split * q + sideCost * (1 + Nat.log 2 (n+1)))
    (le : n ≤ v.inOrder.length+1) :
    w + 1 + k + C_pot_split * z ≤ C_pot_split * p + resumeCost * (1+h) := by
  have dom := Nat.mul_le_mul_left sideCost (branchLog v le)
  unfold resumeCost
  rw [Nat.add_mul,Nat.mul_add (reinsertCost+5),Nat.mul_one,Nat.mul_assoc sideCost]
  omega

theorem lastAppend {xs ys : List Item} (ne : ys ≠ []) : endWord true (xs ++ ys) = endWord true ys := by
  simp [endWord,List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne]

theorem resumeRim_runs {s : Mem} {f : Rows} {xs ys pre suf : List Item}
    {m n : Item} {h phi : ℕ} {v : NTree h}
    (ap : Apart xs n ys phi f s.base) (gp : s.reg 25 = .ptr m.addr)
    (ord : pre ++ m :: suf = xs ++ [n] ++ ys)
    (side : (if s.base.reg reg4 = .nil then xs else ys) = v.inOrder)
    (mem : m ∈ v.inOrder) (nd : (pre ++ m :: suf).Nodup)
    (sort : List.Pairwise (· < ·) ((pre ++ m :: suf).map Item.key))
    (sz : s.size ≤ f.keys.card + 2*(pre.length + (m :: suf).length)) :
    ∃ t q k, resumeRim.Runs s t k (f.keys.card + 2*(pre.length + (m :: suf).length) + 2) ∧
      Divided pre (m :: suf) q f t ∧
      k + C_pot_split * q ≤ C_pot_split * phi + resumeCost * (1+h) + 1 := by
  have sorted : List.Pairwise (· < ·) ((xs ++ n :: ys).map Item.key) := by simpa [ord] using sort
  rw [List.map_append,List.pairwise_append] at sorted
  obtain ⟨u,q,w,setup,d,cost,pivot,gx,gy⟩ := prepareSide_runs ap sorted.2.1
  have nd' : (pre ++ [m] ++ suf).Nodup := by simpa
  have nil : s.reg (lo rNull) = .nil := ap.nil
  by_cases test : s.base.reg reg4 = .nil
  · rw [ite_eq_left test] at side
    obtain ⟨a,b,e⟩ := List.append_of_mem (show m ∈ xs by rw [side]; exact mem)
    have eq : pre ++ [m] ++ suf = a ++ [m] ++ (b ++ n :: ys) := by simpa [e] using ord
    obtain ⟨rfl,rfl⟩ := nodup_append_mid_inj nd' eq
    rw [e] at d gx side
    rw [lastAppend (by simp : m :: b ≠ [])] at gx
    rw [List.map_append,List.pairwise_append] at sort
    obtain ⟨t,z,k,run,done,work⟩ := finishLeft_runs d (pivot.trans gp) gx gy
      (by simpa only [List.cons_append] using sort.2.1)
    have full := Routine.seq_runs gReg setup run
    have eqtest : s.reg (lo reg4) = s.reg (lo rNull) := test.trans nil.symm
    have br := Routine.branch_runs (P := resumeSide false) (Q := resumeSide true)
      (c := .equal (lo reg4) (lo rNull)) (b := true) (by simp [Comparison.target,eqtest]) full
    rw [List.cons_append] at done
    refine ⟨t,z,_,br.mono le_rfl ?_,done,?_⟩
    · have := d.card_le
      simp only [List.length_cons,List.length_append] at sz this ⊢; omega
    · have := resumeCharge v cost work (by rw [side]; omega)
      omega
  · rw [ite_eq_right test] at side
    obtain ⟨a,b,e⟩ := List.append_of_mem (show m ∈ ys by rw [side]; exact mem)
    have eq : pre ++ [m] ++ suf = (xs ++ n :: a) ++ [m] ++ b := by simpa [e] using ord
    obtain ⟨rfl,rfl⟩ := nodup_append_mid_inj nd' eq
    rw [e] at d side
    rw [List.map_append,List.pairwise_append] at sort
    obtain ⟨t,z,k,run,done,work⟩ := finishRight_runs (xs := n :: a) (ys := suf) d
      (pivot.trans gp) gx gy sort.1
    have full := Routine.seq_runs gReg setup run
    have ne : s.reg (lo reg4) ≠ s.reg (lo rNull) := fun he => test (he.trans nil)
    have br := Routine.branch_runs (P := resumeSide false) (Q := resumeSide true)
      (c := .equal (lo reg4) (lo rNull)) (b := false) (by simp [Comparison.target,ne]) full
    refine ⟨t,z,_,br.mono le_rfl ?_,done,?_⟩
    · have := d.card_le
      simp only [List.length_cons,List.length_append] at sz this ⊢; omega
    · have := resumeCharge v cost work (by rw [← side,List.cons_append,List.length_cons])
      omega
