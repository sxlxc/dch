module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Orient
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def orientStep : Step R 10 := .ifEq reg7 reg4 .skip turnStep

def carryRoutine : Prog24 :=
  Routine.seq rGuard climbRoutine
    (Routine.seq rGuard (orientStep.toRoutine rGuard) splitLoopRoutine)

variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

theorem joined_dll (j : Joining l m r (min A B + 1) a f) (i : ℕ) :
    DLLAt a (l.levelAt i ++ r.levelAt i) := by
  by_cases hi : i < min A B + 1
  · exact j.done i hi
  obtain ⟨dl, dr⟩ := j.todo i (by omega)
  rcases (show A < i ∨ B < i by omega) with ha | hb
  · simpa [l.levelAt_gt ha] using dr
  · simpa [r.levelAt_gt hb] using dl

theorem Ready.split {H : ℕ} {ctx : NPath h H} {u v : NTree h}
    (rd : Ready ctx u v m b f g) (j : Joining l m r (min A B + 1) a f)
    (ke : b.keys = a.keys) (dll : ∀ xs, DLLAt a xs → DLLAt b xs)
    (its : ctx.splitItems u v m = sequenceOf l m r)
    (perm : (ctx.ctxAddrs ++ u.allAddrs ++ [m.addr] ++ v.allAddrs).Perm (together l m r))
    (lev : ∀ i, ctx.splitLevel i u v = l.levelAt i ++ r.levelAt i) :
    SplitInv ctx u v m (sequenceOf l m r) b ⟨g, b ∪ f⟩ f := by
  have p := (ctx.ctxAddrs_split_perm u v m).trans perm
  refine ⟨rfl, rd.disj, rd.root, rd.null, rd.gl, rd.gm, rd.gr, its,
    p.nodup_iff.mpr j.nd, j.sorted, ke.trans (j.keys.trans (by ext x; simp only [List.mem_toFinset]; exact p.mem_iff.symm)),
    rd.outer, rd.left, rd.right, rd.item, dll _ j.items, ?_⟩
  intro i _
  rw [lev]
  exact dll _ (joined_dll j i)

def Oriented (l : NTree A) (m : Item) (r : NTree B) (f : Rows) (s : Store24) : Prop :=
  ∃ (h H : ℕ) (ctx : NPath h H) (u v : NTree h) (a : Rows),
    SplitInv ctx u v m (sequenceOf l m r) a s f ∧ a.keys = (together l m r).toFinset ∧ splitCredit ctx u v = l.credit + r.credit

theorem orient_right (le : B ≤ A) (L : Edge true l B) (U : Edge false r B)
    (j : Joining l m r (B+1) a f) (s : Spines L U m g) :
    orientStep.exec ⟨g, a ∪ f⟩ = some ⟨g, a ∪ f⟩ ∧ Oriented l m r f ⟨g, a ∪ f⟩ := by
  have gr := s.right
  rw [U.top] at gr
  have rd : Ready L.ctx L.sub r m a f g :=
    ⟨j.disj, by rw [← L.ctx.plug_rootAddr, L.plug]; exact s.lroot, s.null, s.left,
      s.mid, gr, (L.stored j.left).1, (L.stored j.left).2, j.right, j.mid⟩
  have eq : min A B = B := min_eq_right le
  have z : L.ctx.rightInOrder = [] := L.outside
  refine ⟨Step.exec_ifEq_true (gr.trans s.rroot.symm) rfl,
    B, A, L.ctx, L.sub, r, a, rd.split (a := a) (by rwa [eq]) rfl (fun _ => id) ?_ ?_ ?_, j.keys, ?_⟩
  · simp [sequenceOf, NPath.splitItems, ← congrArg NTree.inOrder L.plug, L.ctx.plug_inOrder, z]
  · have p := L.ctx.ctxAddrs_plug_perm L.sub
    rw [L.plug] at p
    exact (p.symm.append_right _).append_right _
  · intro i
    rw [NPath.splitLevel, ← congrArg (NTree.levelAt i) L.plug]
    split
    · next hi =>
      have zz : L.ctx.rightLevel i = [] := L.levels i (hi.trans le)
      simp [L.ctx.plug_levelAt_le _ hi, zz]
    · next hi =>
      simp [L.ctx.plug_levelAt_gt _ (Nat.lt_of_not_ge hi), r.levelAt_gt (Nat.lt_of_not_ge hi)]
  · rw [splitCredit, ← L.ctx.plug_credit, L.plug]

theorem orient_left (lt : A < B) (L : Edge true l A) (U : Edge false r A)
    (j : Joining l m r (A+1) a f) (s : Spines L U m g) :
    ∃ t, orientStep.exec ⟨g, a ∪ f⟩ = some t ∧ Oriented l m r f t := by
  have gl := s.left
  rw [L.top] at gl
  have ne : g reg7 ≠ g reg4 := by
    rw [s.right, s.rroot]
    exact fun e => lt.ne ((U.root_iff j.parts.2.1).mp (Word.ptr.inj e))
  obtain ⟨b, g', ex, rd, ke, dll⟩ := turn_exec lt U j gl s.right s.mid s.null s.rroot
  have eq : min A B = A := min_eq_left lt.le
  have z : U.ctx.leftInOrder = [] := U.outside
  refine ⟨_, Step.exec_ifEq_false ne ex,
    A, B, U.ctx, l, U.sub, b, rd.split (a := a) (by rwa [eq]) ke dll ?_ ?_ ?_, ke.trans j.keys, ?_⟩
  · simp [sequenceOf, NPath.splitItems, ← congrArg NTree.inOrder U.plug, U.ctx.plug_inOrder,
      z, List.append_assoc]
  · have p := U.ctx.ctxAddrs_plug_perm U.sub
    rw [U.plug] at p
    refine List.Perm.trans ?_ (p.symm.append_left (l.allAddrs ++ [m.addr]))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]; omega
  · intro i
    rw [NPath.splitLevel, ← congrArg (NTree.levelAt i) U.plug]
    split
    · next hi =>
      have zz : U.ctx.leftLevel i = [] := U.levels i (hi.trans lt.le)
      simp [U.ctx.plug_levelAt_le _ hi, zz, List.append_assoc]
    · next hi =>
      simp [U.ctx.plug_levelAt_gt _ (Nat.lt_of_not_ge hi), l.levelAt_gt (Nat.lt_of_not_ge hi)]
  · rw [splitCredit, ← congrArg NTree.credit U.plug, U.ctx.plug_credit]
    omega

def carryCost (k : ℕ) := climbCost (k+1) + orientStep.cost + 3 * K_split + 3

theorem carryRoutine_runs (L : Edge true l 0) (U : Edge false r 0)
    (j : Joining l m r 0 a f) (s : Spines L U m g) (go : g reg8 ≠ g rNull) :
    ∃ t owned root phi work,
      carryRoutine.Runs ⟨g, a ∪ f⟩ t work (t.size + 1) ∧
      t.heap = owned ∪ f ∧ owned.Disjoint f ∧ t.reg rRoot = .ptr root ∧
      Tree24Model root (sequenceOf l m r) phi owned ∧
      work + K_split * phi ≤ K_split * (l.credit + r.credit) + carryCost (min A B) ∧
      (a ∪ f).keys.card ≤ t.size := by
  obtain ⟨b, g', L', U', run, j', s'⟩ := climbRoutine_runs j s go
  have orient : ∃ t, orientStep.exec ⟨g', b ∪ f⟩ = some t ∧ Oriented l m r f t := by
    revert L' U' j' s'
    rcases le_or_gt B A with le | lt
    · rw [min_eq_right le]
      intro L' U' j' s'
      exact ⟨_, orient_right le L' U' j' s'⟩
    · rw [min_eq_left lt.le]
      intro L' U' j' s'
      exact orient_left lt L' U' j' s'
  obtain ⟨u, ex, h, H, ctx, v, w, c, inv, kc, cr⟩ := orient
  obtain ⟨t, owned, root, phi, k, tail, hh, hd, hr, _, _, _, hm, hw, _, bound⟩ :=
    splitLoopRoutine_runs _ _ _ _ _ _ _ _ inv
  rw [cr] at hw
  have mid := (orientStep.sound rGuard ex).1
  have all := Routine.seq_runs rGuard run (Routine.seq_runs rGuard mid tail)
  have sk : c.keys = a.keys := kc.trans j.keys.symm
  rw [sk] at bound
  have size : (b ∪ f).keys.card = (a ∪ f).keys.card := by
    rw [Finmap.keys_union, Finmap.keys_union, j'.keys, j.keys]
  have le : (a ∪ f).keys.card ≤ t.size := by
    rw [Store.size, hh, rows_union_card hd, rows_union_card j.disj]
    omega
  refine ⟨t, owned, root, phi, _, all.mono le_rfl ?_, hh, hd, hr, hm, ?_, le⟩
  · have alloc : orientStep.allocs = 0 := rfl
    simp only [Store.size, alloc, size, max_le_iff] at *
    omega
  · simp only [carryCost, Nat.sub_zero]
    omega
