module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Spine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- The registers contain left root, right root, separator, and the two current nodes. -/
structure Spines {A B h : ℕ} {l : NTree A} {r : NTree B}
    (L : Edge true l h) (U : Edge false r h) (m : Item) (g : Reg) : Prop where
  lroot : g rRoot = .ptr l.rootAddr
  rroot : g reg4 = .ptr r.rootAddr
  mid : g reg6 = .ptr m.addr
  null : g rNull = .nil
  left : g reg5 = .ptr L.sub.rootAddr
  right : g reg7 = .ptr U.sub.rootAddr

def upStep : Step R 10 :=
  .seq (.read reg5 parentField reg5) (.read reg7 parentField reg7)

def testRoots : Step R 10 :=
  .ifEq reg5 rRoot (.clear reg8) (.ifEq reg7 reg4 (.clear reg8) upStep)

def climbStep : Step R 10 := .seq (bridge reg5 reg7) testRoots

def climbRoutine : Prog24 :=
  repeatWhileNeq reg8 rNull rGuard (climbStep.toRoutine rGuard)

def climbCost (n : ℕ) := (climbStep.cost + 2) * n + 1

variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

local macro "updates" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

theorem climb_stop {L : Edge true l h} {U : Edge false r h}
    (j : Joining l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull)
    (endp : h = A ∨ h = B) :
    ∃ b g', climbRoutine.Runs ⟨g, a ∪ f⟩ ⟨g', b ∪ f⟩ (climbCost 1) (a ∪ f).keys.card ∧
      Joining l m r (h+1) b f ∧ Spines L U m g' := by
  obtain ⟨b, ex, j'⟩ := j.advance L U s.left s.right
  let g' := Function.update g reg8 .nil
  have ex' : testRoots.exec ⟨g, b ∪ f⟩ = some ⟨g', b ∪ f⟩ := by
    unfold testRoots
    by_cases eq : g reg5 = g rRoot
    · exact Step.exec_ifEq_true eq rfl
    refine Step.exec_ifEq_false eq (Step.exec_ifEq_true ?_ rfl)
    have ha : h ≠ A := fun e => eq (by rw [s.left, s.lroot, (L.root_iff j.parts.1).mpr e])
    change g reg7 = g reg4
    rw [s.right, s.rroot, (U.root_iff j.parts.2.1).mpr (endp.resolve_left ha)]
  have run := (climbStep.sound rGuard (Step.exec_seq ex ex')).1
  have stop : g' reg8 = g' rNull := by unfold g'; updates; exact s.null.symm
  have full := whileNeq_step (g := rGuard) go run (whileNeq_done stop)
  have size : (b ∪ f).keys.card = (a ∪ f).keys.card := by
    rw [Finmap.keys_union, Finmap.keys_union, j'.keys, j.keys]
  refine ⟨b, g', full.mono (by simp [climbCost]) ?_, j', ?_⟩
  · have alloc : climbStep.allocs = 0 := rfl
    simp [Store.size, alloc, size]
  · constructor <;> unfold g' <;> updates
    exact s.lroot
    exact s.rroot
    exact s.mid
    exact s.null
    exact s.left
    exact s.right

theorem climb_more {L : Edge true l h} {U : Edge false r h}
    (j : Joining l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull)
    (ha : h < A) (hb : h < B) :
    ∃ b g', ∃ (L' : Edge true l (h+1)) (U' : Edge false r (h+1)),
      climbStep.exec ⟨g, a ∪ f⟩ = some ⟨g', b ∪ f⟩ ∧
      Joining l m r (h+1) b f ∧ Spines L' U' m g' ∧ g' reg8 ≠ g' rNull := by
  obtain ⟨b, ex, j'⟩ := j.advance L U s.left s.right
  obtain ⟨L', el⟩ := L.ascend ha
  obtain ⟨U', er⟩ := U.ascend hb
  obtain ⟨rl, hl, pl, _⟩ := L.sub.node_row_stored (L.stored j'.left).2
  obtain ⟨rr, hr, pr, _⟩ := U.sub.node_row_stored (U.stored j'.right).2
  let g1 := Function.update g reg5 (rl parentField)
  let g2 := Function.update g1 reg7 (rr parentField)
  have h1 : (Step.read reg5 parentField reg5).exec ⟨g, b ∪ f⟩ = some ⟨g1, b ∪ f⟩ :=
    Step.exec_read _ _ _ s.left (lookup_union_owned hl)
  have h2 : (Step.read reg7 parentField reg7).exec ⟨g1, b ∪ f⟩ = some ⟨g2, b ∪ f⟩ :=
    Step.exec_read _ _ _ (by change g1 reg7 = _; unfold g1; updates; exact s.right) (lookup_union_owned hr)
  have ne1 : g reg5 ≠ g rRoot := by
    rw [s.left, s.lroot]; exact fun e => ha.ne ((L.root_iff j.parts.1).mp (Word.ptr.inj e))
  have ne2 : g reg7 ≠ g reg4 := by
    rw [s.right, s.rroot]; exact fun e => hb.ne ((U.root_iff j.parts.2.1).mp (Word.ptr.inj e))
  refine ⟨b, g2, L', U', Step.exec_seq ex (Step.exec_ifEq_false ne1
    (Step.exec_ifEq_false ne2 (Step.exec_seq h1 h2))), j', ?_, ?_⟩
  · constructor <;> unfold g2 g1 <;> updates
    exact s.lroot
    exact s.rroot
    exact s.mid
    exact s.null
    rw [pl, el]
    rw [pr, er]
  · unfold g2 g1; updates; exact go

theorem climbRoutine_runs {h : ℕ} {a : Rows} {g : Reg} {L : Edge true l h} {U : Edge false r h}
    (j : Joining l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull) :
    ∃ b g', ∃ (L' : Edge true l (min A B)) (U' : Edge false r (min A B)),
      climbRoutine.Runs ⟨g, a ∪ f⟩ ⟨g', b ∪ f⟩
        (climbCost (min A B + 1 - h)) (a ∪ f).keys.card ∧
      Joining l m r (min A B + 1) b f ∧ Spines L' U' m g' := by
  have ha := L.ctx.height_le
  have hb := U.ctx.height_le
  by_cases eq : h = min A B
  · subst h
    obtain ⟨b, g', run, j', s'⟩ := climb_stop j s go (by omega)
    exact ⟨b, g', L, U, by simpa using run, j', s'⟩
  obtain ⟨c, g1, L1, U1, ex, j1, s1, go1⟩ := climb_more j s go (by omega) (by omega)
  obtain ⟨b, g', L', U', run, j', s'⟩ := climbRoutine_runs j1 s1 go1
  have body := (climbStep.sound rGuard ex).1
  have run' := whileNeq_step (g := rGuard) go body run
  refine ⟨b, g', L', U', run'.mono ?_ ?_, j', s'⟩
  · unfold climbCost
    rw [show min A B + 1 - h = min A B + 1 - (h + 1) + 1 by omega, Nat.mul_succ]
    omega
  · have size : (c ∪ f).keys.card = (a ∪ f).keys.card := by
      rw [Finmap.keys_union, Finmap.keys_union, j1.keys, j.keys]
    have alloc : climbStep.allocs = 0 := rfl
    simp [Store.size, alloc, size]
termination_by min A B - h
decreasing_by omega
