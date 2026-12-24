module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Sever
public import DCH.Unified.Merger.FingerTree24SplitJoin.Join
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows}

/-- The item list is still intact. Exactly the levels below the cursors are cut. -/
structure Cutting (l : NTree A) (m : Item) (r : NTree B) (k : ℕ) (a f : Rows) : Prop where
  disj : a.Disjoint f
  keys : a.keys = (together l m r).toFinset
  nd : (together l m r).Nodup
  sorted : List.Pairwise (· < ·) ((sequenceOf l m r).map Item.key)
  left : l.NodesStored a l.rootAddr
  right : r.NodesStored a r.rootAddr
  mid : ∃ p, ItemStored a p m
  items : DLLAt a ((sequenceOf l m r).map Item.addr)
  done : ∀ i < k, DLLAt a (l.levelAt i) ∧ DLLAt a (r.levelAt i)
  todo : ∀ i ≥ k, DLLAt a (l.levelAt i ++ r.levelAt i)

namespace Cutting

theorem parts (j : Cutting l m r h a f) :
    l.allAddrs.Nodup ∧ r.allAddrs.Nodup ∧ m.addr ∉ l.allAddrs ∧ m.addr ∉ r.allAddrs ∧
    ∀ x ∈ l.allAddrs, ∀ y ∈ r.allAddrs, x ≠ y := by
  have ⟨n, nr, sep⟩ := List.nodup_append.mp j.nd
  have ⟨nl, _, sep'⟩ := List.nodup_append.mp n
  exact ⟨nl, nr, fun hx => sep' _ hx _ (List.mem_singleton_self _) rfl,
    fun hy => sep _ (by simp) _ hy rfl,
    fun x hx y hy => sep x (List.mem_append_left _ hx) y hy⟩

theorem advance (j : Cutting l m r h a f) (L : Edge true l h) (U : Edge false r h)
    {g : Reg} (gl : g reg5 = .ptr L.sub.rootAddr) (gr : g reg7 = .ptr U.sub.rootAddr)
    (gn : g rNull = .nil) :
    ∃ b : Rows, (sever reg5 reg7).exec ⟨g, a ∪ f⟩ = some ⟨g, b ∪ f⟩ ∧
      Cutting l m r (h+1) b f := by
  obtain ⟨nl, nr, ml, mr, sep⟩ := j.parts
  have xl := node_mem L.mem
  have yr := node_mem U.mem
  have cross {i d x y : ℕ} (hx : x ∈ l.levelAt i) (hy : y ∈ r.levelAt d) : x ≠ y :=
    sep x (List.mem_append_right _ (node_mem hx)) y (List.mem_append_right _ (node_mem hy))
  have nd : (l.levelAt h ++ r.levelAt h).Nodup :=
    List.nodup_append.mpr ⟨level_nd nl _, level_nd nr _, fun _ hx _ hy => cross hx hy⟩
  obtain ⟨b, ex, db, ch, dl, dr⟩ := sever_exec j.disj gl gr gn L.endpoint U.endpoint nd
    (j.todo h le_rfl)
  have keep {i x : ℕ} (ne : i ≠ h) (hx : x ∈ l.levelAt i ∨ x ∈ r.levelAt i) :
      b.lookup x = a.lookup x := by
    rcases hx with hx | hx
    · exact ch.other _ (level_ne nl ne hx L.mem) (cross hx U.mem)
    · exact ch.other _ (cross L.mem hx).symm (level_ne nr ne hx U.mem)
  refine ⟨b, ex, db, ch.keys.trans j.keys, j.nd, j.sorted,
    j.left.congr (fun i _ => ch.structural i), j.right.congr (fun i _ => ch.structural i),
    j.mid.imp (fun _ hs => hs.congr (ch.structural _)), dllAt_of_lookup_eq_on j.items ?_, ?_, ?_⟩
  · intro x hx
    simp only [sequenceOf, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact ch.other x (nodup_ne_of_mem_lr nl hx xl)
        (sep _ (List.mem_append_left _ hx) _ (List.mem_append_right _ yr))
    · exact ch.other _ (fun e => ml (e.symm ▸ List.mem_append_right _ xl))
        (fun e => mr (e.symm ▸ List.mem_append_right _ yr))
    · exact ch.other x (sep _ (List.mem_append_right _ xl) _ (List.mem_append_left _ hx)).symm
        (nodup_ne_of_mem_lr nr hx yr)
  · intro i hi
    by_cases eq : i = h
    · subst i; exact ⟨dl, dr⟩
    exact ⟨dllAt_of_lookup_eq_on (j.done i (by omega)).1 (fun _ hx => keep eq (.inl hx)),
      dllAt_of_lookup_eq_on (j.done i (by omega)).2 (fun _ hx => keep eq (.inr hx))⟩
  · intro i hi
    exact dllAt_of_lookup_eq_on (j.todo i (by omega)) fun _ hx => keep (by omega) (List.mem_append.mp hx)

end Cutting

def cutPairStep : Step R 10 := .seq (sever reg5 reg7) testRoots

def cutPairLoop : Prog24 := repeatWhileNeq reg8 rNull rGuard (cutPairStep.toRoutine rGuard)

def cutPairCost (n : ℕ) := (cutPairStep.cost + 2) * n + 1

local macro "updates" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

theorem cutPair_stop {L : Edge true l h} {U : Edge false r h}
    (j : Cutting l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull)
    (endp : h = A ∨ h = B) :
    ∃ b g', cutPairLoop.Runs ⟨g, a ∪ f⟩ ⟨g', b ∪ f⟩ (cutPairCost 1) (a ∪ f).keys.card ∧
      Cutting l m r (h+1) b f ∧ Spines L U m g' := by
  obtain ⟨b, ex, j'⟩ := j.advance L U s.left s.right s.null
  let g' := Function.update g reg8 .nil
  have ex' : testRoots.exec ⟨g, b ∪ f⟩ = some ⟨g', b ∪ f⟩ := by
    unfold testRoots
    by_cases eq : g reg5 = g rRoot
    · exact Step.exec_ifEq_true eq rfl
    refine Step.exec_ifEq_false eq (Step.exec_ifEq_true ?_ rfl)
    have ha : h ≠ A := fun e => eq (by rw [s.left, s.lroot, (L.root_iff j.parts.1).mpr e])
    change g reg7 = g reg4
    rw [s.right, s.rroot, (U.root_iff j.parts.2.1).mpr (endp.resolve_left ha)]
  have run := (cutPairStep.sound rGuard (Step.exec_seq ex ex')).1
  have stop : g' reg8 = g' rNull := by unfold g'; updates; exact s.null.symm
  have full := whileNeq_step (g := rGuard) go run (whileNeq_done stop)
  have size : (b ∪ f).keys.card = (a ∪ f).keys.card := by
    rw [Finmap.keys_union, Finmap.keys_union, j'.keys, j.keys]
  refine ⟨b, g', full.mono (by simp [cutPairCost]) ?_, j', ?_⟩
  · have alloc : cutPairStep.allocs = 0 := rfl
    simp [Store.size, alloc, size]
  · constructor <;> unfold g' <;> updates
    exact s.lroot
    exact s.rroot
    exact s.mid
    exact s.null
    exact s.left
    exact s.right

theorem cutPair_more {L : Edge true l h} {U : Edge false r h}
    (j : Cutting l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull)
    (ha : h < A) (hb : h < B) :
    ∃ b g', ∃ (L' : Edge true l (h+1)) (U' : Edge false r (h+1)),
      cutPairStep.exec ⟨g, a ∪ f⟩ = some ⟨g', b ∪ f⟩ ∧
      Cutting l m r (h+1) b f ∧ Spines L' U' m g' ∧ g' reg8 ≠ g' rNull := by
  obtain ⟨b, ex, j'⟩ := j.advance L U s.left s.right s.null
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

theorem cutPairLoop_runs {h : ℕ} {a : Rows} {g : Reg} {L : Edge true l h} {U : Edge false r h}
    (j : Cutting l m r h a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull) :
    ∃ b g', ∃ (L' : Edge true l (min A B)) (U' : Edge false r (min A B)),
      cutPairLoop.Runs ⟨g, a ∪ f⟩ ⟨g', b ∪ f⟩
        (cutPairCost (min A B + 1 - h)) (a ∪ f).keys.card ∧
      Cutting l m r (min A B + 1) b f ∧ Spines L' U' m g' := by
  have ha := L.ctx.height_le
  have hb := U.ctx.height_le
  by_cases eq : h = min A B
  · subst h
    obtain ⟨b, g', run, j', s'⟩ := cutPair_stop j s go (by omega)
    exact ⟨b, g', L, U, by simpa using run, j', s'⟩
  obtain ⟨c, g1, L1, U1, ex, j1, s1, go1⟩ := cutPair_more j s go (by omega) (by omega)
  obtain ⟨b, g', L', U', run, j', s'⟩ := cutPairLoop_runs j1 s1 go1
  have body := (cutPairStep.sound rGuard ex).1
  have run' := whileNeq_step (g := rGuard) go body run
  refine ⟨b, g', L', U', run'.mono ?_ ?_, j', s'⟩
  · unfold cutPairCost
    rw [show min A B + 1 - h = min A B + 1 - (h + 1) + 1 by omega, Nat.mul_succ]
    omega
  · have size : (c ∪ f).keys.card = (a ∪ f).keys.card := by
      rw [Finmap.keys_union, Finmap.keys_union, j1.keys, j.keys]
    have alloc : cutPairStep.allocs = 0 := rfl
    simp [Store.size, alloc, size]
termination_by min A B - h
decreasing_by omega
