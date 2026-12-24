module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Transfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


abbrev S := R + 4
abbrev Mem := Store S 10
abbrev Code := Routine S 10
abbrev lo (r : Fin R) := Fin.castAdd 4 r
abbrev stopReg : Fin S := 24
abbrev gReg := lo rGuard
abbrev srcRoot := lo rRoot
abbrev srcItem := lo rItem
abbrev accRoot := lo rKey
abbrev accItem := lo rPay

def saveArgs (back : Bool) : Step S 10 :=
  Step.seqList [.copy srcRoot 25, .copy (lo reg21) 26, .copy srcItem 27,
    if back then .copy (lo reg4) srcRoot else
      Step.seqList [.copy accRoot srcRoot, .copy accItem srcItem, .copy (lo reg4) accRoot,
        .copy 27 accItem]]

def restoreArgs : Step S 10 :=
  Step.seqList [.copy srcRoot accRoot, .copy 25 srcRoot, .copy 26 srcItem, .copy 27 accItem]

def callJoin (back : Bool) : Code :=
  Routine.seq gReg ((saveArgs back).toRoutine gReg)
    (Routine.seq gReg (joinRoutine.bank 4) (restoreArgs.toRoutine gReg))

structure Args (back : Bool) (s u : Mem) : Prop where
  heap : u.heap = s.heap
  stop : u.reg stopReg = s.reg stopReg
  root : u.reg 25 = s.reg srcRoot
  next : u.reg 26 = s.reg (lo reg21)
  item : u.reg 27 = s.reg srcItem
  l : u.reg srcRoot = if back then s.reg (lo reg4) else s.reg accRoot
  r : u.reg accRoot = if back then s.reg accRoot else s.reg (lo reg4)
  x : u.reg srcItem = if back then s.reg srcItem else s.reg accItem
  y : u.reg accItem = if back then s.reg accItem else s.reg srcItem

local macro "reg_simp" : tactic =>
  `(tactic| (first | rfl | (dsimp only [Store.put]; repeat (first | rfl | rw [Function.update_self] |
    rw [Function.update_of_ne (by decide)]))))

theorem saveArgs_exec (back : Bool) (s : Mem) :
    ∃ u, (saveArgs back).exec s = some u ∧ Args back s u := by
  cases back <;>
    simp only [saveArgs, ↓reduceIte, Bool.false_eq_true, Step.seqList, Step.exec,
      Option.bind_some, Option.some.injEq] <;>
    refine ⟨_, rfl, ?_⟩ <;> constructor <;> reg_simp

theorem restoreArgs_exec (s : Mem) :
    ∃ u, restoreArgs.exec s = some u ∧ u.heap = s.heap ∧ u.reg stopReg = s.reg stopReg ∧
      u.reg srcRoot = s.reg 25 ∧ u.reg srcItem = s.reg 26 ∧
      u.reg accRoot = s.reg srcRoot ∧ u.reg accItem = s.reg 27 := by
  simp only [restoreArgs, Step.seqList, Step.exec, Option.bind_some,
    Option.some.injEq]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> reg_simp

theorem bankRun {p : Prog24} {s : Mem} {t : Store24} {k peak}
    (run : p.Runs s.base t k peak) :
    ∃ u : Mem, (p.bank 4).Runs s u k peak ∧ u.heap = t.heap ∧
      (∀ i, u.reg (lo i) = t.reg i) ∧ (∀ i : Fin S, R ≤ i.val → u.reg i = s.reg i) := by
  have hr := p.bank_runs s.extra run
  rw [Store.extend_base] at hr
  refine ⟨_, hr, rfl, ?_, ?_⟩
  · intro i; simp [Store.extend, lo]
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin 4, i = Fin.natAdd R j := by
      refine ⟨⟨i.val-R, by unfold S R at *; omega⟩, ?_⟩
      ext; simp; omega
    simp [Store.extend, Store.extra]

def callCost := 3 * C_join + 24

theorem callJoin_runs {s : Mem} {back : Bool} {m : Item} {ys : List Item}
    {a b f : Rows} {p q : ℕ}
    (one : Tree24Model p [m] 1 a) (acc : Model (s.reg accRoot) ys q b)
    (item : s.reg srcItem = .ptr m.addr) (root : s.reg (lo reg4) = .ptr p)
    (endp : s.reg accItem = endWord (!back) ys)
    (hh : s.heap = a ∪ b ∪ f) (d : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (lt : ∀ y ∈ ys, if back then m.key < y.key else y.key < m.key) :
    ∃ t z q' k,
      (callJoin back).Runs s t k (max s.size (t.size + 1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg accRoot) (atEnd (!back) ys m) q' z ∧
      t.reg srcRoot = s.reg srcRoot ∧ t.reg srcItem = s.reg (lo reg21) ∧
      t.reg accItem = .ptr m.addr ∧ t.reg stopReg = s.reg stopReg ∧
      k + C_pot_join * q' ≤ C_pot_join * (q+1) + callCost := by
  obtain ⟨u, prep, args⟩ := saveArgs_exec back s
  have setup := ((saveArgs back).sound gReg prep).1
  have az : (saveArgs back).allocs = 0 := by cases back <;> rfl
  rw [az, Nat.add_zero] at setup
  have inner : ∃ t z q' k,
      joinRoutine.Runs u.base t k (max u.size (t.size+1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg rRoot) (atEnd (!back) ys m) q' z ∧
      k + C_pot_join * q' ≤ C_pot_join * (q+1) + 3*C_join := by
    have l : u.base.reg rRoot = _ := args.l
    have r : u.base.reg rKey = _ := args.r
    have x : u.base.reg rItem = _ := args.x
    have y : u.base.reg rPay = _ := args.y
    have heap : u.base.heap = a ∪ b ∪ f := args.heap.trans hh
    cases back
    · have d' := Finmap.Disjoint.symm _ _ d
      rw [Finmap.union_comm_of_disjoint d] at heap df
      obtain ⟨t,z,q',k,run,ht,dz,hm,hw,_⟩ := joinRoutine_runs (s := u.base)
        (xs := ys) (ys := [m]) (p := q) (q := 1)
        (by rw [l]; exact acc) (.inr ⟨p, r.trans root, one⟩) heap d' df
        (x.trans endp) (y.trans item) (by
          intro i hi j hj; obtain rfl := List.mem_singleton.mp hj; exact lt i hi)
      refine ⟨t,z,q',k,run,ht,dz,hm,hw.trans (Nat.add_le_add_left ?_ _)⟩
      rw [Nat.mul_comm 3]
      apply Nat.mul_le_mul_left
      have := Nat.log_le_self 2 (min ys.length [m].length + 1)
      simp only [List.length_singleton] at *
      omega
    · obtain ⟨t,z,q',k,run,ht,dz,hm,hw,_⟩ := joinRoutine_runs (s := u.base)
        (xs := [m]) (ys := ys) (p := 1) (q := q)
        (.inr ⟨p, l.trans root, one⟩) (by rw [r]; exact acc) heap d df
        (x.trans item) (y.trans endp) (by
          intro i hi j hj; obtain rfl := List.mem_singleton.mp hi; exact lt j hj)
      rw [Nat.add_comm 1 q] at hw
      refine ⟨t,z,q',k,run,ht,dz,hm,hw.trans (Nat.add_le_add_left ?_ _)⟩
      rw [Nat.mul_comm 3]
      apply Nat.mul_le_mul_left
      have := Nat.log_le_self 2 (min [m].length ys.length + 1)
      simp only [List.length_singleton] at *
      omega
  obtain ⟨v,z,q',k,run,hv,dz,hm,hw⟩ := inner
  obtain ⟨w, bank, wh, wr, save⟩ := bankRun run
  obtain ⟨t, post, th, st, rt, it, ac, ai⟩ := restoreArgs_exec w
  have full := Routine.seq_runs gReg setup (Routine.seq_runs gReg bank (restoreArgs.sound gReg post).1)
  refine ⟨t,z,q',_,full.mono le_rfl ?_, th.trans (wh.trans hv),dz, ?_,
    rt.trans ((save _ (by decide)).trans args.root), it.trans ((save _ (by decide)).trans args.next),
    ai.trans ((save _ (by decide)).trans (args.item.trans item)),
    st.trans ((save _ (by decide)).trans args.stop), ?_⟩
  · have az' : restoreArgs.allocs = 0 := rfl
    simp only [Store.size, th, wh, az', args.heap]; omega
  · rw [ac, wr rRoot]; exact hm
  · have n : (saveArgs back).cost ≤ 15 := by cases back <;> decide
    have k' : restoreArgs.cost = 7 := rfl
    unfold callCost; omega
