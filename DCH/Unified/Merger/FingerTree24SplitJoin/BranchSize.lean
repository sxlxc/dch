module

public import DCH.Unified.Merger.FingerTree24SplitJoin.FarSide
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- A height-h tree has at most 4^(h+1)-1 items, including internal slots. -/
theorem branchSize : ∀ {h : ℕ} (t : NTree h), t.inOrder.length + 1 ≤ 4 ^ (h+1)
  | 0,t => by have : t.inOrder.length ≤ 3 := t.hhi; norm_num; omega
  | h+1,t => by
    have len := interleave_length (t.children.map NTree.inOrder) t.items (by simp [t.hlen])
    have sum : ∀ cs : List (NTree h), ((cs.map NTree.inOrder).map List.length).sum + cs.length ≤
        cs.length * 4 ^ (h+1) := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        have := branchSize c
        omega
    have nc := t.hlen
    have le := Nat.mul_le_mul_right (4 ^ (h+1)) (show t.children.length ≤ 4 by have := t.hhi; omega)
    have := sum t.children
    change (interleave (t.children.map NTree.inOrder) t.items).length + 1 ≤ _
    rw [len,pow_succ 4 (h+1)]
    omega

theorem branchLog {h n : ℕ} (t : NTree h) (le : n ≤ t.inOrder.length + 1) :
    1 + Nat.log 2 (n+1) ≤ 4 * (1+h) := by
  have card := branchSize t
  have cap : n+1 ≤ 2 ^ (2*(h+1)+1) := by
    rw [pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide]
    omega
  have lg := (Nat.log_mono_right (b := 2) cap).trans_eq (Nat.log_pow (by decide) _)
  omega

def saveEnds : Step S 10 := .seq (.copy (lo reg21) 26) (.copy srcItem 27)
def prepareSide := Routine.seq gReg (saveEnds.toRoutine gReg) reinsert

theorem prepareSide_runs {s : Mem} {xs ys : List Item} {m : Item} {phi : ℕ} {f : Rows}
    (ap : Apart xs m ys phi f s.base) (sort : List.Pairwise (· < ·) ((m :: ys).map Item.key)) :
    ∃ t q k, prepareSide.Runs s t k (max s.size (t.size + 1)) ∧ Divided xs (m :: ys) q f t ∧
      k + C_pot_split * q ≤ C_pot_split * phi + reinsertCost + 4 ∧
      t.reg 25 = s.reg 25 ∧ t.reg 26 = endWord true xs ∧ t.reg 27 = .ptr m.addr := by
  let u := (s.put 26 (s.reg (lo reg21))).put 27 (s.reg srcItem)
  have ex : saveEnds.exec s = some u := rfl
  have ap' : Apart xs m ys phi f u.base := by
    obtain ⟨a,b,c,l,r,p,q,h,hh,d,e,j,ml,mr,kc,ic,gl,gr,w⟩ := ap.parts
    exact ⟨⟨a,b,c,l,r,p,q,h,hh,d,e,j,ml,mr,kc,ic,gl,gr,w⟩,ap.item,ap.pay,ap.nil,ap.prev⟩
  obtain ⟨t,q,k,run,d,work,keep,first,last⟩ := reinsert_runs ap' sort
  have full := Routine.seq_runs gReg (saveEnds.sound gReg ex).1 run
  refine ⟨t,q,_,full.mono le_rfl ?_,d,?_,keep,first.trans ap.prev,last.trans ap.item⟩
  · change max (s.size+0) (max s.size (t.size+1)) ≤ _; omega
  · change 3 + 1 + k + _ ≤ _; omega
