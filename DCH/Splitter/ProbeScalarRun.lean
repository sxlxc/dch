module

public import DCH.Splitter.ProbeBounds
import Mathlib.Tactic

/-! Evaluate one scalar stage with a single reusable binary stack. No operation takes an integer quotient. The first bisection consumes the stack of precomputed powers once. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

def narrow (read : Bits) (lo hi : ℕ) (xs : List ℕ) : Choice × Option (List ℕ) :=
  match xs with
  | [] => (.pause,none)
  | q::tail =>
    let half := if hi-lo+1≤2*q then q-1 else q
    let j := lo+half
    match probe read j with
    | .found i => (.found i,some xs)
    | .suspend => (.pause,some xs)
    | .left => (.next (.narrow lo (j-1)),some tail)
    | .right => (.next (.narrow (j+1) hi),some tail)

def one (read : Bits) (pow : List ℕ) (flags : Option (List ℕ)) :
    Cursor → Choice × Option (List ℕ) × ℕ
  | .grow l h z => (step read (.grow l h z),none,16)
  | .narrow lo hi =>
    let init := match flags with
      | some xs => (xs,0)
      | none => unpack pow (hi-lo+1) 0 []
    let out := narrow read lo hi init.1
    (out.1,out.2,init.2+16)

def destination (s : Cursor) : Choice → Cursor
  | .next t => t
  | _ => s

def unpaid (k : ℕ) (flags : Option (List ℕ)) :=
  match flags with
  | some _ => 0
  | none => 6*(k+1)+1

theorem narrow_spec {lo hi : ℕ} {read : Bits} {xs : List ℕ}
    (ready : Fits (hi-lo+1) xs) (legal : Legal c (.narrow lo hi))
    (same : step c.inspect (.narrow lo hi)=step read (.narrow lo hi)) :
    let out := narrow read lo hi xs
    out.1=step c.inspect (.narrow lo hi) ∧
      Stack (destination (.narrow lo hi) out.1) out.2 ∧ out.2≠none := by
  obtain ⟨q,tail,rfl,eq,_,_⟩ := midpoint (show Valid c lo hi from legal).ordered ready
  rw [same,narrow,←eq,step]
  dsimp only
  conv_rhs at same => rw [step]
  cases e : probe read (lo+(hi-lo)/2) <;> rw [e] at same
  · exact ⟨rfl,ready,by simp⟩
  · exact ⟨rfl,ready,by simp⟩
  · exact ⟨rfl,midpoint_next ready legal same,by simp⟩
  · exact ⟨rfl,midpoint_next ready legal same,by simp⟩

variable {s : Cursor} {k m : ℕ} {flags : Option (List ℕ)} {guess : Bits}

theorem one_spec (legal : Legal c s) (ready : Stack s flags)
    (near : Near n m s) (short : m<k)
    (agree : Agrees n (radius k) c.inspect guess) :
    let out := one guess (powers (k+1)) flags s
    out.1=step c.inspect s ∧ Stack (destination s out.1) out.2.1 ∧
      out.2.2+unpaid k out.2.1≤unpaid k flags+16 := by
  have same := near.compare agree (by unfold radius;gcongr;omega)
  cases s with
  | grow lo hi z =>
    cases flags with
    | some => exact False.elim ready
    | none => exact ⟨same.symm,by simp [one,Stack],by simp [one,unpaid,Nat.add_comm]⟩
  | narrow lo hi =>
    have ans {xs : List ℕ} (fit : Fits (hi-lo+1) xs) :=
      narrow_spec fit legal same
    cases flags with
    | some xs =>
      obtain ⟨eq,ok,pos⟩ := ans ready
      refine ⟨eq,ok,?_⟩
      simp only [one]
      cases h : (narrow guess lo hi xs).2 with
      | none => contradiction
      | some => exact le_rfl
    | none =>
      have bound := narrow_near near (show Valid c lo hi from legal).bounded
      have large : 1<2^k := one_lt_pow₀ (by decide) (by omega)
      have size : hi-lo+1<2^(k+1) := by
        have le : 2^m≤(2:ℕ)^k := by gcongr
        rw [pow_succ]
        omega
      obtain ⟨code,work⟩ := unpacked (k+1) (hi-lo+1) 0 [] size Codes.zero
      rw [Nat.zero_mul,Nat.zero_add] at code
      obtain ⟨eq,ok,pos⟩ := ans ⟨_,code,le_rfl,by omega⟩
      refine ⟨eq,ok,?_⟩
      simp only [one,work]
      cases h : (narrow guess lo hi (unpack (powers (k+1)) (hi-lo+1) 0 []).1).2 with
      | none => contradiction
      | some => simp [unpaid]

end Replay
end DCH.OracleArray.ProbeTree
