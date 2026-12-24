module
public import DCH.Unified.Merger.SplitterFast.Blocks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open ProtectedSearch
variable {s right : Mem} {orig xs ys zs : List Item} {h g b f : Rows} {p q : ℕ}
  {c : ProtectedColoring orig.length} {oracle : Program} {cost : ℕ}

/-- The two choices have fixed side bits. No global rank is materialized. -/
def sides : Micro := .seqList [.ifEq 31 27 (.copy 30 17) (.copy 31 17),
  .copy 25 16,.const 0 18,.const 1 19]
def edge (oracle : Program) := seq (liftCode (sides.toRoutine 27)) (pairCode oracle)
def sideOf (j : ℕ) : Action → Action
  | .found i => .found (i-j)
  | a => a

theorem localProbe (f : ℕ → Bits) (j : ℕ) :
    probe (fun i => f (j+i)) 0 = sideOf j (probe f j) := by
  simp only [probe,Nat.add_zero]
  split_ifs <;> simp [sideOf]

theorem edge_runs (a : Stage s right xs ys zs p q h g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig) :
    ∃ t, Run (edge oracle) s t (2*cost+36) s.size ∧ Preserved s t ∧
      Seen t (fun i => ptr (xs ++ ys ++ zs) (xs.length+i)) 0 (sideOf xs.length (probe c.inspect xs.length)) := by
  let u := (((s.put 17 (other s)).put 16 (s.reg 25)).put 18 (num 0)).put 19 (num 1)
  have load_ : (sides.toRoutine 27).Runs s u 8 s.size := by
    refine (Step.sound _ _ ?_).1
    simp +decide [sides,Step.seqList,Step.exec,Store.put,a.left.null,num,other,u]
    split <;> rfl
  have ku : Preserved s u := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [u,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have co : Oracle oracle cost f (u.reg 4) (u.reg 5) orig c := by
    rw [ku.reg 4 (by decide),ku.reg 5 (by decide)];exact color
  have len : (xs ++ ys ++ zs).length = orig.length := by simpa [values] using congrArg List.length eq
  have rd := co.access eq a.access.1 a.access.2 (by simp at len;omega : xs.length ≤ orig.length)
  obtain ⟨t,go,k,out⟩ := pair_runs (j:=0) (row:=fun i => ptr (xs ++ ys ++ zs) (xs.length+i))
    (read:=fun i => c.inspect (xs.length+i)) (keepReady ku a.left).null
    (by simp +decide [u,Store.put,a.fingers.1]) (by simp +decide [u,Store.put,a.fingers.2])
    (by simp +decide [u,Store.put]) (by simp [u,Store.put]) rd.1 rd.2
  rw [localProbe] at out
  exact ⟨t,((lifted load_).seq go).mono (by omega) (by change max s.size s.size ≤ _;omega),
    ku.trans k,out⟩
