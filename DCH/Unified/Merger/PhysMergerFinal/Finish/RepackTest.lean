module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStable
import Mathlib.Tactic

/-! A marked neighbor may carry a scalar only if the adjacent cuts are identical. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack

def matchesMark (a b : Word) := a = b ∨ a = .scalar 1

def test (l c r : Word) : Prop :=
  c = .scalar 1 ∨ c ≠ .nil ∧ matchesMark l c ∧ matchesMark r c

def sound (x : Data) (D : ℕ → Prop) := ∀ i, D i → Deep x i

def tag (D : ℕ → Prop) (v : Loc) :=
  if D v.addr then Word.scalar 1 else optPtr v.shortcut

theorem read_mark (rd : row 7 = optPtr v.shortcut) :
    compress D v.addr row 7 = tag D v := by
  by_cases m : D v.addr
  · rw [compress_mark m,tag,ite_eq_left m]
  rw [compress_keep m,tag,ite_eq_right m,rd]

def follows (x : Data) (pre : List Loc) (q : Word) :=
  q = before pre ∨ ∃ xs l, pre = xs ++ [l] ∧ q = .scalar 1 ∧ Deep x l.addr

def precedes (x : Data) (tail : List Loc) (w : Word) :=
  w = after tail ∨ ∃ r ys, tail = r::ys ∧ w = .scalar 1 ∧ Deep x r.addr

theorem next (safe : sound x D) (v : Loc) (pre : List Loc) :
    follows x (pre ++ [v]) (tag D v) := by
  by_cases m : D v.addr
  · exact .inr ⟨pre,v,rfl,ite_eq_left m,safe _ m⟩
  exact .inl (by simp [tag,m,before])

theorem left (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (m : follows x pre q) :
    matchesMark q (optPtr v.shortcut) ↔ before pre = optPtr v.shortcut := by
  rcases m with rfl|⟨xs,l,rfl,rfl,hit⟩
  · simp [matchesMark,before,opt_one]
  have eq : x.lane d = xs ++ l::v::tail := by simpa using lane
  simp [matchesMark,before,a.neighbor eq (.inl hit)]

theorem right (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (m : precedes x tail w) :
    matchesMark w (optPtr v.shortcut) ↔ after tail = optPtr v.shortcut := by
  rcases m with rfl|⟨r,ys,rfl,rfl,hit⟩
  · simp [matchesMark,after,opt_one]
  simp [matchesMark,after,←a.neighbor lane (.inr hit)]

theorem correct (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (safe : sound x D) (prev : follows x pre q) (ahead : precedes x tail w) :
    test q (tag D v) w ↔ Deep x v.addr := by
  by_cases m : D v.addr
  · exact iff_of_true (.inl (ite_eq_left m)) (safe _ m)
  rw [test,tag,ite_eq_right m,left a lane prev,right a lane ahead,a.deep_iff lane]
  exact or_iff_right opt_one

theorem ahead (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Packed D h g) (safe : sound x D) :
    ∃ w, precedes x tail w ∧
      (front (tail.map Loc.addr) = .nil ∧ w = .nil ∨
        ∃ i row, front (tail.map Loc.addr) = .ptr i ∧ g.lookup i = some row ∧ row 7 = w) := by
  cases tail with
  | nil => exact ⟨.nil,.inl rfl,.inl ⟨rfl,rfl⟩⟩
  | cons r tail =>
    obtain ⟨_,rd,_,mark⟩ := a.cell d (pre++[v]) r tail (by simp [lane])
    refine ⟨tag D r,?_,.inr ⟨_,_,rfl,mask.read rd,read_mark mark⟩⟩
    by_cases hit : D r.addr
    · exact .inr ⟨r,tail,rfl,ite_eq_left hit,safe _ hit⟩
    exact .inl (ite_eq_right hit)

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
