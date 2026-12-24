module

public import DCH.Splitter.ProbeDynamicSeek
import Mathlib.Tactic

/-! A successful three-block search leaves two ordinary pointer trees. The wide branch pays for materializing the smaller wing and the short branch keeps both large exterior trees intact. No logarithmic join cost is hidden in the representation. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

structure Joined (α : Type) where
  left : Tower α 0
  fresh : List α
  right : Tower α 0

def Joined.rows (z : Joined α) := items z.left++z.fresh++items z.right
def Joined.start (z : Joined α) := (items z.left).length
def Joined.stop (z : Joined α) := z.start+z.fresh.length
def Joined.saved (z : Joined α) := bank z.left+bank z.right+92*z.fresh.length

inductive Finish (z : Joined α) (n a b i : ℕ) (p : α) : Pieces α → ℕ → Prop
  | narrow (short : b-a≤min a (n-b)) :
      Finish z n a b i p (center z.left z.fresh z.right a i p).1
        ((center z.left z.fresh z.right a i p).2+1)
  | wide {u k out j} (wide : min a (n-b)<b-a)
      (copy : Merge (append z.left z.fresh).1 z.right u k)
      (split_ : AtRank u n i out j) :
      Finish z n a b i p out ((append z.left z.fresh).2+k+j+1)

inductive Divide (z : Joined α) (t : Tape α) (h : Input α) (n a b : ℕ) (p : α) :
    Pieces α → ℕ → Prop
  | run {i k j out} (seek : Rank t p h n a b i k) (finish : Finish z n a b i p out j) :
      Divide z t h n a b p out (k+j+1)

variable {z : Joined α} {n a b i : ℕ} {row : ℕ → α} {t : Tape α}

theorem divide (ok : t.Maps n row) (uniq : Unique row n) (seq : Fits row 0 n z.rows)
    (la : z.start=a) (lb : z.stop=b)
    (near : Reach n a b i) (real : 0 < i ∧ i≤n) :
    ∃out k,Divide z t (front row n a b) n a b (row i) out k ∧ out.Valid z.rows i ∧
      k+out.bank≤z.saved+60 := by
  have length_ : z.rows.length=n := by simpa only [Nat.zero_add] using seq.1
  have at_ : z.rows[i-1]?=some (row i) := by
    rw [List.getElem?_eq_getElem (by omega),seq.2,Nat.zero_add,Nat.sub_add_cancel (by omega)]
  have order : a+z.fresh.length=b := by rw [←la];exact lb
  have full := length_
  rw [Joined.rows,List.length_append,List.length_append] at full
  change (items z.left).length=a at la
  obtain ⟨fee,seek_,paid⟩ := rank ok uniq (by omega : b≤n) near real
  unfold Reach at near
  split at near
  · rename_i short
    obtain ⟨valid_,cost⟩ := center_spec (l:=z.left) (r:=z.right) (fresh:=z.fresh)
      at_ real.1 (by omega) (by omega)
    rw [la] at valid_ cost
    refine ⟨_,_,.run seek_ (.narrow short),valid_,?_⟩
    unfold Joined.saved
    omega
  · rename_i wide
    obtain ⟨form,lp⟩ := append_spec z.left z.fresh
    obtain ⟨u,k,combine_,eq,mp⟩ := merge (append z.left z.fresh).1 z.right
    rw [form] at eq mp
    rw [List.length_append] at mp
    have contents : items u=z.rows := eq
    obtain ⟨out,j,go,fit,fee⟩ := at_rank (t:=u) (by rw [contents];exact length_) real
    rw [contents] at fit
    have := Nat.log2_le_self (min i (n+1-i))
    unfold SplitterTree.limit at fee
    refine ⟨_,_,.run seek_ (.wide (by omega) combine_ go),fit,?_⟩
    unfold Joined.saved
    omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
