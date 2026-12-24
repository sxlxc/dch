module
public import DCH.Unified.Merger.SplitterFast.Joined
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def vacancy : Micro := .seq (.clear 27)
  (.ifEq 0 27 (.ifEq 7 27 (.copy 31 30) (.copy 7 30)) (.copy 0 30))
def join : Code := Routine.seq 27 (vacancy.toRoutine 27)
  (Routine.branch (.equal 30 27) (.skip 32 10) joinCode)

theorem root_nil {root l r : Word} {xs : Entries} {p : ℕ} {a : Rows}
    (g : Rep root l r xs p a) : (root = .nil ↔ xs = []) ∧ (xs = [] → a = ∅) := by
  obtain ⟨ys,m,rfl,_⟩ := g.unpack
  rcases m with ⟨rfl,rfl,_,rfl⟩|⟨_,rfl,b⟩
  · simp [FingerTree24SplitJoin.entries]
  · simp [FingerTree24SplitJoin.entries,b.nonempty]

def vacantState (s : Mem) :=
  (s.put 27 .nil).put 30 (if s.reg 0 = .nil then
    if s.reg 7 = .nil then s.reg 31 else s.reg 7 else s.reg 0)

theorem vacancy_runs (s : Mem) :
    (vacancy.toRoutine 27).Runs s (vacantState s) 5 s.size := by
  refine (Step.sound _ _ ?_).1
  simp +decide [vacancy,Step.exec,vacantState,Store.put]
  split_ifs <;> rfl

theorem vacancy_test {s : Mem} {xs ys : Entries} {mid : List Item} {a b : Rows} {p q : ℕ}
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (cur : s.reg 31 = firstPtr mid) :
    (vacantState s).reg 30 = (vacantState s).reg 27 ↔ xs ++ values mid ++ ys = [] := by
  have empt : firstPtr mid = .nil ↔ mid = [] := by cases mid <;> simp [firstPtr,optPtr]
  simp +decide [vacantState,Store.put,cur,values]
  split_ifs <;> simp_all only [(root_nil l).1,(root_nil r).1] <;> tauto
