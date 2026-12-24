module

public import DCH.Splitter.ProbeClipKeys
import Mathlib.Tactic

/-! Two capped finger searches recover the exact relation to a monotone threshold throughout the two fringes. The caps bound the depth of both searches, even for a threshold near the center. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


open Replay
variable {w : Span L} {test : ℕ → Bool} {threshold lo hi : ℕ}

def limitKey (w : Span L) (k : ℕ) := min (w.past-1) (w.base+2^k)
def beginKey (w : Span L) (k : ℕ) := max w.base (w.past-(2^k+3))

theorem cheap {x k : ℕ} (close : x≤limitKey w k ∨ beginKey w k≤x) :
    allowance w (x+1)≤k+3 := by
  unfold allowance SplitterTree.limit
  let j := min (x+1-w.base) (w.size+1-(x+1-w.base))
  have small : j<2^(k+3) := by
    have pos : 0<2^k := by positivity
    unfold j Span.size
    unfold limitKey beginKey at close
    rw [pow_add]
    norm_num
    omega
  by_cases ne : j=0
  · change j.log2+1≤_
    rw [ne]
    simp
  · have : ¬ k+3≤j.log2 := fun ge => small.not_ge ((Nat.le_log2 ne).mp ge)
    change j.log2+1≤_
    omega

structure Caps where
  left : ℕ
  right : ℕ
  work : ℕ

def caps (e : Ends w) (test : ℕ → Bool) (k : ℕ) : Caps :=
  let l := locate t L.rootHeight test w.base (limitKey w k) e.first e.last
  let r := locate t L.rootHeight test (beginKey w k) (w.past-1) e.first e.last
  let a := if test (w.base+1) then l.1+1-w.base else 0
  ⟨a,r.1+1-w.base,l.2+r.2+4⟩

def Caps.read (v : Caps) (k i : ℕ) := decide (i≤ if i≤radius k then v.left else v.right)

theorem caps_spec (keys : Ranked L) (e : Ends w) (k : ℕ)
    (checked : ∀i,test i=true ↔ i≤w.base+threshold) (fits : threshold≤w.size) :
    let data := caps e test k
    data.work≤4*k+22 ∧
      ∀i,i≤radius k ∨ w.size≤ i+radius k →
        (data.read k i=true ↔ i≤threshold) := by
  have proper := w.proper
  have pos : 0<2^k := by positivity
  let lo := beginKey w k
  let hi := limitKey w k
  have first : w.base≤hi ∧ hi<w.past := by unfold hi limitKey;omega
  have last : w.base≤lo ∧ lo<w.past := by unfold lo beginKey;omega
  let l := locate t L.rootHeight test w.base hi e.first e.last
  let r := locate t L.rootHeight test lo (w.past-1) e.first e.last
  obtain ⟨left,feeL⟩ := locate_spec keys e checked le_rfl first.1 first.2
  obtain ⟨right,feeR⟩ := locate_spec keys e checked last.1 (show lo≤w.past-1 by omega) (by omega)
  have nearL := cheap (w:=w) (k:=k) (x:=target w.base hi (w.base+threshold))
    (.inl (by change _≤hi;unfold target;omega))
  have nearR := cheap (w:=w) (k:=k) (x:=target lo (w.past-1) (w.base+threshold))
    (.inr (by unfold target lo;omega))
  refine ⟨?_,?_⟩
  · change l.2+r.2+4≤_
    change l.2≤_ at feeL
    change r.2≤_ at feeR
    omega
  · intro i close
    change l.1=target w.base hi (w.base+threshold) at left
    change r.1=target lo (w.past-1) (w.base+threshold) at right
    have edge : test (w.base+1)=true ↔ 1≤threshold := by rw [checked];omega
    simp only [Caps.read,decide_eq_true_eq]
    change (i≤ if i≤radius k then
      (if test (w.base+1) then l.1+1-w.base else 0) else r.1+1-w.base) ↔ _
    rw [left,right]
    unfold target lo beginKey hi limitKey
    unfold Span.size at fits close
    unfold radius at close ⊢
    simp only [edge]
    split_ifs <;> omega

end Interval
end DCH.OracleArray.ProbeTree
