module

public import DCH.Splitter.ProbeScalarRun
public import DCH.Splitter.ProbePointed
import Mathlib.Tactic

/-! The deterministic trial can run entirely with scalar comparisons, doubling, subtraction, and one stack of logarithmic size. Its measured work is covered by the same charge used in the tie-resolution theorem. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

def issue (prev now : Bits) (pow : List ℕ) (flags : Option (List ℕ)) :
    Mode → Mode × Option (List ℕ) × ℕ
  | .old s =>
    let z := one prev pow flags s
    let next : Mode := match z.1 with
      | .found i => .done i
      | .pause => .new s
      | .next t => .old t
    (next,z.2)
  | .new s =>
    let z := one now pow flags s
    let next : Mode := match z.1 with
      | .found i => .done i
      | .pause => .new s
      | .next t => .new t
    (next,z.2)
  | .done i => (.done i,flags,0)

def execute (prev now : Bits) (pow : List ℕ) :
    ℕ → Mode → Option (List ℕ) → Option ℕ × ℕ
  | 0,.done i,_ => (some i,0)
  | 0,_,_ => (none,0)
  | j+1,st,flags =>
    let s := issue prev now pow flags st
    let x := execute prev now pow j s.1 s.2.1
    (x.1,s.2.2+x.2)

def Prepared (c d : ProtectedColoring n) (depth : ℕ) (flags : Option (List ℕ)) : Mode → Prop
  | .old s => Legal c s ∧ Near n depth s ∧ Stack s flags
  | .new s => Legal d s ∧ Near n depth s ∧ Stack s flags
  | .done _ => True

variable {m k : ℕ} {flags : Option (List ℕ)} {st : Mode} {guess guess' : Bits}

theorem issued (ok : Prepared c d m flags st) (short : m<k) (hm : c.Shrinks d)
    (old : Agrees n (radius k) c.inspect guess)
    (new : Agrees n (radius k) d.inspect guess') :
    let out := issue guess guess' (powers (k+1)) flags st
    out.1=tick guess guess' st ∧
      out.2.2+unpaid k out.2.1≤unpaid k flags+16 ∧
      Prepared c d (m+1) out.2.1 out.1 := by
  have more {s : Cursor} (h : Near n m s) : Near n (m+1) s := by
    cases s <;> simp only [Near,pow_succ] at h ⊢ <;> omega
  cases st with
  | done i => exact ⟨rfl,by dsimp only [issue];omega,trivial⟩
  | old s =>
    obtain ⟨legal,near,ready⟩ := ok
    obtain ⟨eq,valid,fee⟩ := one_spec legal ready near short old
    have same := near.compare old (by unfold radius;gcongr;omega)
    rw [eq] at valid
    dsimp only [issue,tick]
    rw [eq,←same]
    refine ⟨by cases step c.inspect s <;> rfl,fee,?_⟩
    cases h : step c.inspect s with
    | found => trivial
    | pause => rw [h] at valid;exact ⟨legal.shrink hm,more near,valid⟩
    | next t => rw [h] at valid;exact ⟨legal.next h,near.change h,valid⟩
  | new s =>
    obtain ⟨legal,near,ready⟩ := ok
    obtain ⟨eq,valid,fee⟩ := one_spec legal ready near short new
    have same := near.compare new (by unfold radius;gcongr;omega)
    rw [eq] at valid
    dsimp only [issue,tick]
    rw [eq,←same]
    refine ⟨by cases step d.inspect s <;> rfl,fee,?_⟩
    cases h : step d.inspect s with
    | found => trivial
    | pause => rw [h] at valid;exact ⟨legal,more near,valid⟩
    | next t => rw [h] at valid;exact ⟨legal.next h,near.change h,valid⟩

theorem executed {j : ℕ} (ok : Prepared c d m flags st) (room : m+j≤k) (hm : c.Shrinks d)
    (old : Agrees n (radius k) c.inspect guess)
    (new : Agrees n (radius k) d.inspect guess') :
    let z := execute guess guess' (powers (k+1)) j st flags
    z.1=trial guess guess' j st ∧ z.2≤unpaid k flags+16*j := by
  induction j generalizing m st flags with
  | zero => cases st <;> exact ⟨rfl,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨eq,fee,next⟩ := issued (k:=k) ok (by omega) hm old new
    obtain ⟨answer,cost⟩ := ih next (by omega)
    rw [execute,trial]
    dsimp only
    rw [←eq]
    exact ⟨answer,by omega⟩

theorem no_division (pos : 0<k) (hm : c.Shrinks d)
    (old : Agrees n (radius k) c.inspect guess)
    (new : Agrees n (radius k) d.inspect guess') :
    let z := execute guess guess' (powers (k+1)) k (.old (start n)) none
    Make 1 [] (k+1) (2^(k+1)) (powers (k+1)) (3*(k+1)+1) ∧
      z.1=trial guess guess' k (.old (start n)) ∧ 3*(k+1)+1+z.2≤32*k+8 := by
  have ok : Prepared c d 0 none (.old (start n)) := by
    have := c.redEnd.isLt
    refine ⟨⟨⟨Nat.zero_le _,le_rfl,Nat.zero_le _,by omega⟩,by decide⟩,?_,trivial⟩
    simp [Near,start]
  obtain ⟨answer,cost⟩ := executed (j:=k) ok (by omega) hm old new
  rw [unpaid] at cost
  exact ⟨by simpa [powers] using make 0 (k+1),answer,by omega⟩

end Replay
end DCH.OracleArray.ProbeTree
