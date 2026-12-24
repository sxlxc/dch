module

public import DCH.Unified.Merger.CertRefine.Color
public import DCH.Unified.Merger.FingerTree24SplitJoin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Splitter (OpenTreeRep OpenShape firstPtr lastPtr values)
open scoped Classical

namespace SplitterIO
abbrev Entries := List (ℝ × Word)
abbrev ClosedRep := Word → (xs : Entries) → ProtectedColoring xs.length → ℕ → Rows 10 → Prop

theorem model {r xs p h} (a : OpenShape r xs p h) :
    FingerTree24SplitJoin.Model r xs p h := by
  cases a with
  | empty => exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | live hm => exact .inr ⟨_,rfl,hm⟩

theorem endpoints {s xs p h f} (a : OpenTreeRep s xs p h f) :
    Rep (s.reg 0) (s.reg 24) (s.reg 25) (values xs) p h := by
  rw [a.left,a.right]
  simpa [FingerTree24SplitJoin.endWord,firstPtr,lastPtr,values,FingerTree24SplitJoin.entries] using (model a.shape).toRep

def allBoth (xs : Entries) : ProtectedColoring xs.length :=
  ⟨⟨xs.length,Nat.lt_succ_self _⟩,0⟩

def joined (xs mid ys : Entries) : ProtectedColoring (xs ++ mid ++ ys).length :=
  ⟨⟨xs.length + mid.length,by simp⟩,⟨xs.length,by simp⟩⟩

theorem joined_inspect (xs mid ys : Entries) (i : ℕ) :
    (joined xs mid ys).inspect i =
      (decide (i ≤ xs.length + mid.length),decide (xs.length < i)) := rfl

/-- The oracle can rely on its two immutable descriptors and the caller's
frame. The splitter may change the item address while retaining the payload. -/
def Oracle (code : Routine Color.R 10) (cost : ℕ) (f : Rows 10) (red blue : Word)
    (xs : Entries) (c : ProtectedColoring xs.length) : Prop :=
  ∀ (i : Fin xs.length) (s : Color.State) (a : ℕ),
    (∀ j r, f.lookup j = some r → s.heap.lookup j = some r) →
    s.reg (Color.port 4) = red → s.reg (Color.port 5) = blue →
    s.reg (Color.port 1) = .ptr a → Splitter.Points s.heap (.ptr a) xs[i].2 →
    ∃ t, code.Runs s t cost s.size ∧ t.heap = s.heap ∧
      t.reg (Color.port 2) = Splitter.bitWord (c.inspect (i.val+1)).1 ∧
      t.reg (Color.port 3) = Splitter.bitWord (c.inspect (i.val+1)).2 ∧
      ∀ j : Fin 32, j ≠ 2 → j ≠ 3 → t.reg (Color.port j) = s.reg (Color.port j)

/-- A pause retains the closed handle in 0. A split returns open roots and
fingers in (0,24,25) and (7,8,9), and pivot key and payload in (2,3). -/
def Reply (closed : ClosedRep) (scale : ℕ) (xs : Entries)
    (c : ProtectedColoring xs.length) (t : Color.State) (f : Rows 10) (phi : ℕ) : Prop :=
  (t.reg (Color.port 29) = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg (Color.port 0)) xs c phi h) ∨
  (t.reg (Color.port 29) = .scalar 1 ∧
    ∃ i x l r p q, c.Uncolored i ∧ (xs.take i).getLast? = some x ∧
      (xs.drop (i-1)).head? = some x ∧ t.reg (Color.port 2) = .scalar x.1 ∧
      t.reg (Color.port 3) = x.2 ∧ t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
      Rep (t.reg (Color.port 0)) (t.reg (Color.port 24)) (t.reg (Color.port 25)) (xs.take i) p l ∧
      Rep (t.reg (Color.port 7)) (t.reg (Color.port 8)) (t.reg (Color.port 9)) (xs.drop (i-1)) q r ∧
      phi = scale * (p+q))

end SplitterIO

open SplitterIO

/-- Open operations and the two tree primitives below use their verified
implementations directly. Closed operations must account for suspended
state and consume all retired records, including the fresh packet. -/
structure PhysSplitterContract where
  C : ℕ
  positive : 0 < C
  scale : ℕ
  scale_pos : 0 < scale
  closed : ClosedRep
  close : Splitter.Code
  join : Splitter.Code
  query : Routine Color.R 10 → Routine Color.R 10
  reclaim : Splitter.Code
  space : ∀ {w xs c p h}, closed w xs c p h → h.keys.card ≤ C * (1 + xs.length)
  sorted : ∀ {w xs c p h}, closed w xs c p h → (xs.map Prod.fst).Pairwise (· < ·)
  close_runs : ∀ {s xs p h f}, OpenTreeRep s xs p h f →
    ∃ t q a k, close.Runs s t k (f.keys.card + C*(1+xs.length)) ∧
      t.heap = a ∪ f ∧ a.Disjoint f ∧ closed (t.reg 0) (values xs) (allBoth _) q a ∧
      k + q ≤ scale*p + C*(1+xs.length)
  join_runs : ∀ (s : Splitter.Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows 10) (p q : ℕ),
    Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a →
    Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b →
    s.reg 26 = .scalar xs.length → s.reg 10 = .scalar ys.length →
    Splitter.Packet f mid g → s.reg 31 = firstPtr mid →
    s.heap = a ∪ b ∪ g → a.Disjoint b → (a ∪ b).Disjoint g →
    ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·) →
    ∃ t z h k, join.Runs s t k (f.keys.card + C*(1+xs.length+mid.length+ys.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧
      closed (t.reg 0) _ (joined xs (values mid) ys) z h ∧
      k + z ≤ scale*(p+q) + C*(1+mid.length)
  query_runs : ∀ (s : Color.State) (xs : Entries) (old c : ProtectedColoring xs.length)
      (p : ℕ) (a f : Rows 10) (oracle : Routine Color.R 10) (cost : ℕ),
    closed (s.reg (Color.port 0)) xs old p a → s.heap = a ∪ f → a.Disjoint f →
    old.Shrinks c → Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) xs c →
    ∃ t q k, (query oracle).Runs s t k (f.keys.card + C*(1+xs.length)) ∧
      Reply closed scale xs c t f q ∧ k + (1+cost)*q ≤ (1+cost)*(p+C)
  reclaim_runs : ∀ (s : Splitter.Mem) {xs c p a f}, closed (s.reg 0) xs c p a →
    s.heap = a ∪ f → a.Disjoint f →
    ∃ t, reclaim.Runs s t (C*(1+a.keys.card)) s.size ∧ t.heap = f

namespace PhysSplitterContract
abbrev ofList := Splitter.ofListRoutine
abbrev extendLeft := Splitter.extendLeftRoutine
abbrev extendRight := Splitter.extendRightRoutine
abbrev deleteMin := Splitter.deleteMinRoutine
abbrev deleteMax := Splitter.deleteMaxRoutine
abbrev reclaimOpen := Splitter.reclaimTreeRoutine
abbrev splitAt := FingerTree24SplitJoin.splitAtRoutine
abbrev joinTrees := FingerTree24SplitJoin.joinRoutine

alias ofList_runs := Splitter.ofListRoutine_runs
alias extendLeft_runs := Splitter.extendLeftRoutine_runs
alias extendRight_runs := Splitter.extendRightRoutine_runs
alias deleteMin_runs := Splitter.deleteMinRoutine_runs
alias deleteMax_runs := Splitter.deleteMaxRoutine_runs
alias reclaimOpen_runs := Splitter.reclaimTreeRoutine_runs
alias splitAt_runs := FingerTree24SplitJoin.splitAtRoutine_rep_runs
alias joinTrees_runs := FingerTree24SplitJoin.joinRoutine_rep_runs
end PhysSplitterContract

end DCH.Unified.Merger.CertRefine
