module

public import DCH.Splitter.ProbeTrial
import Mathlib.Tactic

/-! A scalar implementation of bisection without a floor instruction. Doubling builds a short power stack. A single descending greedy pass stores successive high prefixes, reused by both possible child widths. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

/-- Stack in decreasing order. The initial top power is also the radius
before the last unit of sentinel padding. -/
def powers : ℕ → List ℕ
  | 0 => []
  | k+1 => 2^k::powers k

inductive Make : ℕ → List ℕ → ℕ → ℕ → List ℕ → ℕ → Prop
  | stop {p xs} : Make p xs 0 p xs 1
  | next {p xs d stop stack work} (rest : Make (2*p) (p::xs) d stop stack work) :
      Make p xs (d+1) stop stack (work+3)

theorem make (k d : ℕ) :
    Make (2^k) (powers k) d (2^(k+d)) (powers (k+d)) (3*d+1) := by
  induction d generalizing k with
  | zero => exact .stop
  | succ d ih =>
    have h := ih (k+1)
    rw [powers,pow_succ,show k+1+d=k+(d+1) by omega,Nat.mul_comm (2^k)] at h
    rw [show 3*(d+1)+1=3*d+1+3 by omega]
    exact .next h

inductive Codes : ℕ → List ℕ → Prop
  | zero : Codes 0 []
  | bit {high n xs} (tail : Codes high xs) (digit : 2*high≤n ∧ n≤2*high+1) :
      Codes n (high::xs)

/-- The scalar accumulator stores the high prefix determined so far.
Reading one power, comparing and subtracting, doubling the accumulator
and recording its old value take at most six scalar and link operations. -/
def unpack : List ℕ → ℕ → ℕ → List ℕ → List ℕ × ℕ
  | [],_,_,acc => (acc,1)
  | p::xs,n,h,acc =>
    let tail := if n<p then unpack xs n (2*h) (h::acc)
      else unpack xs (n-p) (2*h+1) (h::acc)
    (tail.1,tail.2+6)

theorem unpacked (d n h : ℕ) (acc : List ℕ) (small : n<2^d) (code : Codes h acc) :
    let q := unpack (powers d) n h acc
    Codes (h*2^d+n) q.1 ∧ q.2=6*d+1 := by
  induction d generalizing n h acc with
  | zero =>
    have z : n=0 := by rw [pow_zero] at small;omega
    simp [z,unpack,powers,code]
  | succ d ih =>
    rw [powers,unpack]
    rw [pow_succ] at small ⊢
    split
    next lt =>
      obtain ⟨shape,work⟩ := ih n _ _ lt (Codes.bit code ⟨le_rfl,by omega⟩)
      rw [show h*(2^d*2)+n=2*h*2^d+n by ring]
      exact ⟨shape,by dsimp only;omega⟩
    next ge =>
      obtain ⟨shape,work⟩ := ih (n-2^d) (2*h+1) _ (by omega) (Codes.bit code (by omega))
      rw [show h*(2^d*2)+n=(2*h+1)*2^d+(n-2^d) by rw [add_mul,one_mul,
        Nat.add_assoc,Nat.add_sub_of_le (by omega)];ring]
      exact ⟨shape,by dsimp only;omega⟩

def Fits (width : ℕ) (xs : List ℕ) :=
  ∃n,Codes n xs ∧ width≤n ∧ n≤width+1

theorem prepare {n k : ℕ} (pos : 0<k) (small : n≤2^k+1) :
    Make 1 [] (k+1) (2^(k+1)) (powers (k+1)) (3*(k+1)+1) ∧
    Fits n (unpack (powers (k+1)) n 0 []).1 ∧
    3*(k+1)+1+(unpack (powers (k+1)) n 0 []).2+16*k≤32*k+8 := by
  have large : 1<2^k := by exact one_lt_pow₀ (by decide) pos.ne'
  obtain ⟨code,fee⟩ := unpacked (k+1) n 0 [] (by rw [pow_succ];omega) Codes.zero
  rw [Nat.zero_mul,Nat.zero_add] at code
  exact ⟨by simpa [powers] using make 0 (k+1),⟨n,code,le_rfl,by omega⟩,by omega⟩

/-- One stack read, a comparison, and a decrement suffice. The local
width and the same tail represent either child. A suspended query keeps
the head to repeat its comparison on the new coloring. -/
theorem midpoint {xs : List ℕ} {lo hi : ℕ} (ord : lo≤hi)
    (valid : Fits (hi-lo+1) xs) :
    ∃q tail,xs=q::tail ∧ (hi-lo)/2=(if hi-lo+1≤2*q then q-1 else q) ∧
      Fits ((hi-lo)/2) tail ∧ Fits (hi-lo-(hi-lo)/2) tail := by
  obtain ⟨n,shape,lower,upper⟩ := valid
  cases shape with
  | zero => omega
  | @bit q _ rest code eq =>
    exact ⟨q,rest,rfl,by split <;> omega,⟨q,code,by omega⟩,⟨q,code,by omega⟩⟩

theorem narrow_near {lo hi k : ℕ} (room : Near n k (.narrow lo hi)) (stop : hi≤n) :
    hi-lo+1≤2^k+1 := by rw [Near] at room;omega

theorem permanent {lo hi : ℕ} {read : Bits} {next : Cursor}
    (move : step read (.narrow lo hi)=.next next) : ∃l h,next=.narrow l h := by
  rw [step] at move
  split at move <;> first | contradiction | cases move;exact ⟨_,_,rfl⟩

end Replay
end DCH.OracleArray.ProbeTree
