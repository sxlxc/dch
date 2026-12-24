module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceBlock
import Mathlib.Tactic

/-! The no-division replay needs one short stack of successive high prefixes. It suffices to store the current high prefix and one dyadic rational with a single additional bit per push. The terminal bit makes the empty stack unambiguous. Pop uses a comparison with one half and constant-degree arithmetic. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

inductive Packed : ℕ → List ℕ → ℝ → Prop
  | nil : Packed 0 [] (1/2)
  | lower {u : ℕ} {xs : List ℕ} {x : ℝ} (rest : Packed u xs x) : Packed (2*u) (u::xs) (x*(1/2))
  | upper {u : ℕ} {xs : List ℕ} {x : ℝ} (rest : Packed u xs x) : Packed (2*u+1) (u::xs) ((x+1)*(1/2))

variable {acc : List ℕ}
theorem Packed.range (h : Packed u acc x) : 0<x ∧ x<1 := by
  induction h with
  | nil => norm_num
  | lower _ ih | upper _ ih => constructor <;> linarith

theorem Packed.live (h : Packed u (z::acc) x) : x≠1/2 := by
  cases h with
  | lower rest => linarith [rest.range.2]
  | upper rest => linarith [rest.range.1]

/-- Slots 20 and 21 hold the high prefix and the stack, 23 the current power
and 24 the unconsumed low digits. -/
def push : Line :=
  test 24 23
    (ar .add 20 20 20 ▷ₛ ar .mul 21 13 21)
    (ar .sub 24 23 24 ▷ₛ ar .add 20 20 20 ▷ₛ ar .add 20 12 20 ▷ₛ
      ar .add 21 12 21 ▷ₛ ar .mul 21 13 21) ▷ₛ
  ar .mul 23 13 23

def power : ℕ → ℝ
  | 0 => 1/2
  | k+1 => 2^k

theorem power_double (k : ℕ) : power (k+1)*(1/2)=power k := by
  cases k with
  | zero => simp [power]
  | succ => rw [power,power,pow_succ];ring

theorem power_full (k : ℕ) : 1/2<power (k+1) :=
  lt_of_lt_of_le (by norm_num : (1:ℝ)/2<1) (one_le_pow₀ (by norm_num))

structure StackAt (a : Bank) (u : ℕ) (acc : List ℕ) : Prop where
  high : a 20=u
  digits : Packed u acc (a 21)

structure Packing (a : Bank) (k n u : ℕ) (acc : List ℕ) : Prop extends StackAt a u acc where
  weight : a 23=power k
  left : a 24=n

theorem pushes (units : Units a) (st : Packing a (k+1) n u acc) :
    if n < 2^k then Packing (push.act a) k n (2*u) (u::acc)
    else Packing (push.act a) k (n-2^k) (2*u+1) (u::acc) := by
  have pred : (push.act a) 23=power k := by
    dsimp only [push,chain,test]
    split <;> change a 23*a 13=power k <;> rw [st.weight,units.half,power_double]
  have test_ : a 24<a 23 ↔ n < 2^k := by
    rw [st.left,st.weight,power]
    norm_cast
  split
  next lt =>
    refine ⟨⟨?_,?_⟩,pred,?_⟩
    · simp only [push,chain,test,ite_eq_left (test_.mpr lt)]
      change a 20+a 20=↑(2*u)
      rw [st.high];push_cast;ring
    · simp only [push,chain,test,ite_eq_left (test_.mpr lt)]
      change Packed _ _ (a 21*a 13)
      rw [units.half]
      exact st.digits.lower
    simp only [push,chain,test,ite_eq_left (test_.mpr lt)]
    exact st.left
  next ge =>
    refine ⟨⟨?_,?_⟩,pred,?_⟩
    · simp only [push,chain,test,ite_eq_right (mt test_.mp ge)]
      change a 20+a 20+a 12=↑(2*u+1)
      rw [st.high,units.one];push_cast;ring
    · simp only [push,chain,test,ite_eq_right (mt test_.mp ge)]
      change Packed _ _ ((a 21+a 12)*a 13)
      rw [units.one,units.half]
      exact st.digits.upper
    simp only [push,chain,test,ite_eq_right (mt test_.mp ge)]
    change a 24-a 23=↑(n-2^k)
    rw [st.left,st.weight,power,Nat.cast_sub (le_of_not_gt ge),Nat.cast_pow,Nat.cast_ofNat]

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
