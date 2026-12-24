module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Peel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


abbrev scanL := lo reg5
abbrev scanR := lo reg6
abbrev flag := lo reg8

def scanStep : Step S 10 :=
  .ifEq scanL srcItem (.copy srcItem flag)
    (.ifEq scanR srcItem (.copy srcItem flag)
      (.seq (.read scanL nextField scanL) (.read scanR prevField scanR)))

def scanLoop := repeatWhileNeq flag srcItem gReg (scanStep.toRoutine gReg)

def scanInit : Step S 10 :=
  Step.seqList [.copy accRoot scanL, .copy accItem scanR, .clear flag]

def scanRoutine := Routine.seq gReg (scanInit.toRoutine gReg) scanLoop

structure Unchanged (s t : Mem) : Prop where
  heap : t.heap = s.heap
  keep : ∀ i, i ≠ scanL → i ≠ scanR → i ≠ flag → t.reg i = s.reg i

theorem Unchanged.trans {s t u} (h : Unchanged s t) (k : Unchanged t u) : Unchanged s u :=
  ⟨k.heap.trans h.heap, fun i x y z => (k.keep i x y z).trans (h.keep i x y z)⟩

theorem scanLoop_runs {s : Mem} {xs : List ℕ} {i j p : ℕ}
    (dll : DLLAt s.heap xs) (nd : xs.Nodup)
    (ij : i ≤ p) (jp : p ≤ j) (nj : j < xs.length)
    (gl : s.reg scanL = .ptr (xs[i]'(by omega))) (gr : s.reg scanR = .ptr xs[j])
    (gp : s.reg srcItem = .ptr (xs[p]'(by omega))) (go : s.reg flag ≠ s.reg srcItem) :
    ∃ t, scanLoop.Runs s t (7 * (min (p-i) (j-p) + 1) + 1) s.size ∧
      Unchanged s t ∧ (t.reg scanL = t.reg srcItem ↔ p-i ≤ j-p) := by
  have left : s.reg scanL = s.reg srcItem ↔ i = p := by
    rw [gl, gp, Word.ptr.injEq, nd.getElem_inj_iff]
  have right : s.reg scanR = s.reg srcItem ↔ j = p := by
    rw [gr, gp, Word.ptr.injEq, nd.getElem_inj_iff]
  by_cases stop : i = p ∨ j = p
  · let u := s.put flag (s.reg srcItem)
    have ex : scanStep.exec s = some u := by
      by_cases eq : i = p
      · exact Step.exec_ifEq_true (left.mpr eq) rfl
      exact Step.exec_ifEq_false (mt left.mp eq)
        (Step.exec_ifEq_true (right.mpr (stop.resolve_left eq)) rfl)
    have eq : u.reg flag = u.reg srcItem := by
      dsimp only [u,Store.put]; rw [Function.update_self, Function.update_of_ne (by decide)]
    have run := whileNeq_step (g := gReg) go (scanStep.sound gReg ex).1 (whileNeq_done eq)
    refine ⟨u, run.mono ?_ ?_, ⟨rfl, fun _ _ _ h => Function.update_of_ne h _ _⟩, ?_⟩
    · change 5 + 2 + 1 ≤ _; omega
    · change max (max s.size (s.size+0)) (max s.size s.size) ≤ _; omega
    · dsimp only [u,Store.put]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), left]; omega
  · have hi : i+1 < xs.length := by omega
    have hj : j-1 < xs.length := by omega
    obtain ⟨rl, hl, _, hn⟩ := dll i (by omega)
    obtain ⟨rr, hr, hp, _⟩ := dll j nj
    rw [List.getElem?_eq_getElem hi] at hn
    rw [List.getElem?_eq_getElem hj] at hp
    let v := s.put scanL (rl nextField)
    let u := v.put scanR (rr prevField)
    have ex1 := Step.exec_read scanL nextField scanL (s := s) gl hl
    have ex2 := Step.exec_read scanR prevField scanR (s := v)
      (by dsimp only [v, Store.put]; rw [Function.update_of_ne (by decide)]; exact gr) hr
    have ex : scanStep.exec s = some u := Step.exec_ifEq_false
      (mt left.mp (by omega)) (Step.exec_ifEq_false (mt right.mp (by omega)) (Step.exec_seq ex1 ex2))
    have keep (k) (a : k ≠ scanL) (b : k ≠ scanR) : u.reg k = s.reg k := by
      dsimp only [u,v,Store.put]; rw [Function.update_of_ne b, Function.update_of_ne a]
    have l : u.reg scanL = .ptr xs[i+1] := by
      dsimp only [u,v,Store.put]; rw [Function.update_of_ne (by decide), Function.update_self, hn]; rfl
    have r : u.reg scanR = .ptr xs[j-1] := by
      dsimp only [u,Store.put]; rw [Function.update_self, hp]; rfl
    have pivot := keep srcItem (by decide) (by decide)
    obtain ⟨t, tail, same, pos⟩ := scanLoop_runs (s := u) (i := i+1) (j := j-1)
      (p := p) (xs := xs) dll nd (by omega) (by omega) hj l r (pivot.trans gp)
      (by rw [pivot, keep flag (by decide) (by decide)]; exact go)
    have full := whileNeq_step go (scanStep.sound gReg ex).1 tail
    refine ⟨t, full.mono ?_ ?_, Unchanged.trans (t := u) ⟨rfl, fun k a b _ => keep k a b⟩ same, ?_⟩
    · have cost : scanStep.cost = 5 := rfl
      rw [cost]; omega
    · change max (max s.size (s.size+0)) (max s.size s.size) ≤ _; omega
    · rw [pos]; omega
termination_by j-i
decreasing_by omega

theorem scanRoutine_runs {s : Mem} {pre suf : List Item} {m : Item}
    (dll : DLLAt s.heap ((pre ++ m :: suf).map Item.addr))
    (nd : ((pre ++ m :: suf).map Item.addr).Nodup)
    (gl : s.reg accRoot = endWord false (pre ++ m :: suf))
    (gr : s.reg accItem = endWord true (pre ++ m :: suf))
    (gp : s.reg srcItem = .ptr m.addr) :
    ∃ t, scanRoutine.Runs s t (7 * min pre.length suf.length + 14) s.size ∧
      Unchanged s t ∧ (t.reg scanL = t.reg srcItem ↔ pre.length ≤ suf.length) := by
  let xs := (pre ++ m :: suf).map Item.addr
  have len : xs.length = pre.length + suf.length + 1 := by simp [xs]; omega
  let u := ((s.put scanL (s.reg accRoot)).put scanR (s.reg accItem)).put flag .nil
  have ex : scanInit.exec s = some u := rfl
  have same : Unchanged s u := by
    refine ⟨rfl, ?_⟩
    intro k l r z
    dsimp only [u, Store.put]
    rw [Function.update_of_ne z, Function.update_of_ne r, Function.update_of_ne l]
  have l : u.reg scanL = .ptr (xs[0]'(by omega)) := by
    dsimp only [u,Store.put]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self, gl]
    change optPtr xs.head? = _
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < xs.length)]; rfl
  have r : u.reg scanR = .ptr (xs[xs.length-1]'(by omega)) := by
    dsimp only [u,Store.put]
    rw [Function.update_of_ne (by decide), Function.update_self, gr]
    change optPtr xs.getLast? = _
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : xs.length-1 < xs.length)]; rfl
  have pivot : u.reg srcItem = .ptr (xs[pre.length]'(by omega)) := by
    rw [same.keep _ (by decide) (by decide) (by decide), gp]
    simp [xs]
  have go : u.reg flag ≠ u.reg srcItem := by
    rw [pivot]; dsimp only [u, Store.put]; rw [Function.update_self]; simp
  obtain ⟨t, tail, preserve, pos⟩ := scanLoop_runs (s := u) (xs := xs)
    (i := 0) (p := pre.length) (j := xs.length-1) dll nd (by omega) (by omega)
      (by omega) l r pivot go
  have full := Routine.seq_runs gReg (scanInit.sound gReg ex).1 tail
  refine ⟨t, full.mono ?_ ?_, same.trans preserve, ?_⟩
  · have cost : scanInit.cost = 5 := rfl
    rw [cost]; omega
  · change max (s.size+0) s.size ≤ _; omega
  · rw [pos]; omega
