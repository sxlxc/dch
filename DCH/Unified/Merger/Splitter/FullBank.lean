module
public import DCH.Unified.Merger.Splitter.ClosedTree
public import DCH.Unified.Merger.CertRefine.Contract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

/-- Save selected ports in the scratch bank only during a non-oracle call. -/
def protect (code : Code) : List (Fin 32) → Program
  | [] => liftCode code
  | i::is =>
    let j := tmp (Fin.ofNat _ is.length)
    seq (Assignment.routine (.copy (Color.port i) j) 10)
      (seq (protect code is) (Assignment.routine (.copy j (Color.port i)) 10))

def overlay (is : List (Fin 32)) (s t : Mem) : Mem :=
  ⟨fun i => if i ∈ is then s.reg i else t.reg i,t.heap⟩

variable {s t : Mem} {code : Code} {w peak : ℕ}

theorem put_hi (s : Mem) (e : Extra) (j : Fin SymbolicApply.MarkRegs) (x : Word) :
    (s.extend e).put (tmp j) x = s.extend (Function.update e j x) := by
  simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Function.update_of_ne (show Fin.castAdd SymbolicApply.MarkRegs k ≠ tmp j from high_ne k j)]
    simp
  · simp [tmp,Function.update_apply]

theorem put_lo (s : Mem) (e : Extra) (j : Fin 32) (x : Word) :
    (s.extend e).put (Color.port j) x = (s.put j x).extend e := by
  simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [Color.port,Function.update_apply]
  · rw [Function.update_of_ne (show Fin.natAdd 32 k ≠ Color.port j from (high_ne j k).symm)]
    simp

theorem protect_aux (r : code.Runs s t w peak) (is : List (Fin 32))
    (bound : is.length ≤ SymbolicApply.MarkRegs) (e : Extra) :
    ∃ f : Extra, (protect code is).Runs (s.extend e) ((overlay is s t).extend f)
      (w+4*is.length) peak ∧ ∀ j, is.length ≤ j.val → f j = e j := by
  induction is generalizing e with
  | nil =>
    exact ⟨e,by simpa [overlay,protect,liftCode] using code.bank_runs e r,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons] at bound
    let j := Fin.ofNat SymbolicApply.MarkRegs is.length
    have val : j.val = is.length := Nat.mod_eq_of_lt bound
    let a := Function.update e j (s.reg i)
    have cp : (Assignment.routine (.copy (Color.port i) (tmp j)) 10).Runs (s.extend e)
        (s.extend a) 1 s.size := by
      apply Assignment.runs
      simp [Assignment.eval,put_hi,a]
    obtain ⟨f,mid,keep⟩ := ih (by omega) a
    have back : (Assignment.routine (.copy (tmp j) (Color.port i)) 10).Runs
        ((overlay is s t).extend f) ((overlay (i::is) s t).extend f) 1 t.size := by
      apply Assignment.runs
      have get : ((overlay is s t).extend f).reg (tmp j) = s.reg i := by
        simp [Store.extend,tmp,keep j val.ge,a]
      have eq : (overlay is s t).put i (s.reg i) = overlay (i::is) s t := by
        simp only [overlay,Store.put,Store.mk.injEq,and_true]
        funext k
        by_cases h : k = i <;> simp [h]
      simp only [Assignment.eval,get,put_lo,eq]
    have hs := r.input_size
    have ht := r.output_size
    refine ⟨f,(Routine.seq_runs (Color.port 27) cp (Routine.seq_runs (Color.port 27) mid back)).mono
      (by rw [List.length_cons];omega) (by omega),?_⟩
    intro k hk
    rw [List.length_cons] at hk
    rw [keep k (by omega)]
    exact Function.update_of_ne (show k ≠ j by omega) _ _

theorem protect_runs (is : List (Fin 32)) (bound : is.length ≤ SymbolicApply.MarkRegs)
    (r : code.Runs s t w peak) :
    Run (protect code is) s (overlay is s t) (w+4*is.length) peak := by
  intro e
  obtain ⟨f,h,_⟩ := protect_aux r is bound e
  exact ⟨f,h⟩

def scale := C_pot_join
def insertFee := K_del * extendCost
theorem scale_pos : 0 < scale := by
  exact Nat.mul_pos (show 0 < K_del by unfold K_del;omega)
    (show 0 < K_split by unfold K_split;omega)

theorem scaled {p q b : ℕ} (h : w + C_pot_ins*q ≤ C_pot_ins*p + b) :
    w + scale*q ≤ scale*p + K_del*b := by
  have le := Nat.mul_le_mul_left K_del h
  simp only [Nat.mul_add,←Nat.mul_assoc] at le
  exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left w (show 0 < K_del by
    unfold K_del;omega)) _) le

theorem weighted {p q b c : ℕ} (h : w+q ≤ p+b) :
    w+(1+c)*q ≤ (1+c)*(p+b) := by
  have := Nat.mul_le_mul_left (1+c) h
  rw [Nat.mul_add] at this
  exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left w (by omega : 0 < 1+c)) _) this

theorem Run.input (h : Run o s t w peak) : s.size ≤ peak := by
  obtain ⟨_,r⟩ := h (fun _ => .nil)
  exact r.input_size

theorem Run.output (h : Run o s t w peak) : t.size ≤ peak := by
  obtain ⟨_,r⟩ := h (fun _ => .nil)
  exact r.output_size

end DCH.Unified.Merger.Splitter.Full
