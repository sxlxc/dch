module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Adjacent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

def seam (a : Rows) (l : NTree A) (r : NTree B) : Border :=
  ⟨a,min A B,fun i => l.levelAt i ++ r.levelAt i⟩

theorem Ready.adjacent {H : ℕ} {ctx : NPath h H} {u v : NTree h}
    (rd : Ready ctx u v m b f g) (j : Adjacent l m r a f)
    (ke : b.keys = a.keys) (dll : ∀ (bd : Border) i xs, bd.links i a xs → bd.links i b xs)
    (low : min A B ≤ h)
    (its : ctx.splitItems u v m = sequenceOf l m r)
    (perm : (ctx.ctxAddrs ++ u.allAddrs ++ [m.addr] ++ v.allAddrs).Perm (together l m r))
    (lev : ∀ i, ctx.splitLevel i u v = l.levelAt i ++ r.levelAt i) :
    OpenInv (seam a l r) ctx u v m (sequenceOf l m r) b ⟨g, b ∪ f⟩ f := by
  have p := (ctx.ctxAddrs_split_perm u v m).trans perm
  refine ⟨rfl, rd.disj, rd.root, rd.null, rd.gl, rd.gm, rd.gr, its,
    p.nodup_iff.mpr j.nd, j.sorted, ke.trans (j.keys.trans (by ext x; simp only [List.mem_toFinset]; exact p.mem_iff.symm)),
    rd.outer, rd.left, rd.right, rd.item, low, dll _ _ _ (fun _ _ v hv => ⟨v,hv,rfl,rfl⟩), ?_⟩
  intro i _
  rw [lev]
  apply dll
  by_cases le : i ≤ min A B
  · simp only [Border.links,seam,le,↓reduceIte]
    exact ⟨trivial,fun _ _ v hv => ⟨v,hv,rfl,rfl⟩⟩
  exact (Border.closed (show (seam a l r).height < i from Nat.lt_of_not_ge le)).mpr (j.upper i (by omega))

def OpenOriented (a : Rows) (l : NTree A) (m : Item) (r : NTree B) (f : Rows) (s : Store24) : Prop :=
  ∃ (h H : ℕ) (ctx : NPath h H) (u v : NTree h) (b : Rows),
    OpenInv (seam a l r) ctx u v m (sequenceOf l m r) b s f ∧ H = max A B ∧ b.keys = (together l m r).toFinset ∧ splitCredit ctx u v = l.credit + r.credit

theorem adjacent_right (le : B ≤ A) (L : Edge true l B) (U : Edge false r B)
    (j : Adjacent l m r a f) (s : Spines L U m g) :
    orientStep.exec ⟨g, a ∪ f⟩ = some ⟨g, a ∪ f⟩ ∧ OpenOriented a l m r f ⟨g, a ∪ f⟩ := by
  have gr := s.right
  rw [U.top] at gr
  have rd : Ready L.ctx L.sub r m a f g :=
    ⟨j.disj, by rw [← L.ctx.plug_rootAddr, L.plug]; exact s.lroot, s.null, s.left,
      s.mid, gr, (L.stored j.left).1, (L.stored j.left).2, j.right, j.mid⟩
  have eq : min A B = B := min_eq_right le
  have z : L.ctx.rightInOrder = [] := L.outside
  refine ⟨Step.exec_ifEq_true (gr.trans s.rroot.symm) rfl,
    B, A, L.ctx, L.sub, r, a, rd.adjacent j rfl (fun _ _ _ => id) eq.le ?_ ?_ ?_, (max_eq_left le).symm, j.keys, ?_⟩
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

theorem adjacent_left (lt : A < B) (L : Edge true l A) (U : Edge false r A)
    (j : Adjacent l m r a f) (s : Spines L U m g) :
    ∃ t, orientStep.exec ⟨g, a ∪ f⟩ = some t ∧ OpenOriented a l m r f t := by
  have gl := s.left
  rw [L.top] at gl
  have ne : g reg7 ≠ g reg4 := by
    rw [s.right, s.rroot]
    exact fun e => lt.ne ((U.root_iff j.parts.2.1).mp (Word.ptr.inj e))
  obtain ⟨b, g', ex, rd, ke, dll⟩ := adjacentTurn lt U j gl s.right s.mid s.null s.rroot
  have eq : min A B = A := min_eq_left lt.le
  have z : U.ctx.leftInOrder = [] := U.outside
  refine ⟨_, Step.exec_ifEq_false ne ex,
    A, B, U.ctx, l, U.sub, b, rd.adjacent j ke dll eq.le ?_ ?_ ?_, (max_eq_right lt.le).symm, ke.trans j.keys, ?_⟩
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
