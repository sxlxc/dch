module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSnapshot
import Mathlib.Tactic

/-! A replayed trace changes only the recorded old site pointers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}



abbrev Idx := Fin reserve
abbrev View := Idx → Word
abbrev Reader := Store reserve 10
abbrev Try := Step reserve 10
abbrev Scrub := Routine reserve 10

variable {idx : Idx} {vs_ : View} {src dst gs : List Idx}
  {h' g : Heap} {i : ℕ} {row : Row} {m n : Reader}

set_option maxRecDepth 16384

def savedAt (vs : View) (src : List Idx) (w : Word) := ∃ i ∈ src, w = vs i

def eraseAt (vs : View) (src gs : List Idx) (i : ℕ) (row : Row) :=
  if savedAt vs src (.ptr i) ∧ savedAt vs gs (row 8) then Function.update row 8 Word.nil else row

structure Replay (vs : View) (src gs : List Idx) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  rows : ∀ i row, h.lookup i = some row → g.lookup i = some (eraseAt vs src gs i row)

theorem Replay.empty (h : Heap) (vs : View) (gs : List Idx) : Replay vs [] gs h h :=
  ⟨rfl,fun _ _ lk => by simpa [eraseAt,savedAt] using lk⟩

theorem Replay.cons (one : Replay vs_ [idx] gs h h') (rest : Replay vs_ src gs h' g) :
    Replay vs_ (idx::src) gs h g := by
  refine ⟨rest.keys.trans one.keys,?_⟩
  intro j r lk
  rw [rest.rows _ _ (one.rows j r lk)]
  have eq : savedAt vs_ (idx :: src) (.ptr j) ↔
      savedAt vs_ [idx] (.ptr j) ∨ savedAt vs_ src (.ptr j) := by
    simp [savedAt]
  rw [eraseAt,eraseAt,eraseAt,eq]
  split_ifs <;> first | rfl | tauto | simp

def test (idx : Idx) : List Idx → Try
  | [] => .skip
  | j::js => .ifEq 1 j (.write idx 8 0) (test idx js)

theorem test_exec (nil : m.reg 0 = .nil) (addr : m.reg idx = .ptr i)
    (lk : m.heap.lookup i = some row) (pos : m.reg 1 = row 8) :
    (test idx gs).exec m = some {m with heap :=
      (if savedAt m.reg gs (row 8) then m.heap.insert i (Function.update row 8 .nil) else m.heap)} := by
  induction gs with
  | nil => simp [test,Step.exec,savedAt]
  | cons j js ih =>
    have eq : savedAt m.reg (j :: js) (row 8) ↔ row 8 = m.reg j ∨ savedAt m.reg js (row 8) := by
      simp [savedAt]
    by_cases hit : row 8 = m.reg j
    · rw [ite_eq_left (eq.mpr (.inl hit))]
      simp [test,Step.exec,addr,lk,nil,pos,hit]
    rw [test,Step.exec,ite_eq_right (by rwa [pos]),ih]
    simp only [eq,hit,false_or]

theorem test_cost (idx : Idx) (gs : List Idx) : (test idx gs).cost ≤ 2 * gs.length + 1 := by
  induction gs with
  | nil => simp [test,Step.cost]
  | cons j js ih => simp only [test,Step.cost,List.length_cons];omega

theorem test_space (idx : Idx) (gs : List Idx) : (test idx gs).allocs = 0 := by
  induction gs with
  | nil => rfl
  | cons j js ih => simp [test,Step.allocs,ih]

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
