module
public import DCH.Unified.Merger.Splitter.FullBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

structure Side (v : Regs) (xs : List Item) (p : ℕ) (a : Rows) : Prop where
  shape : OpenShape (v 7) xs p a
  left : v 8 = firstPtr xs
  right : v 9 = lastPtr xs

structure Pair (s : Mem) (xs ys : List Item) (p q : ℕ) (a b f : Rows) : Prop where
  main : OpenTreeRep s xs p a (b ∪ f)
  side : Side s.reg ys q b
  dis : b.Disjoint f

variable {s t : Mem} {xs ys : List Item} {p q : ℕ} {a b f : Rows}

theorem Side.rep (u : Side s.reg ys q b) : Rep (s.reg 7) (s.reg 8) (s.reg 9) (values ys) q b := by
  rw [u.left,u.right]
  simpa [FingerTree24SplitJoin.endWord,firstPtr,lastPtr,values,FingerTree24SplitJoin.entries]
    using (SplitterIO.model u.shape).toRep

theorem Side.card (u : Side s.reg ys q b) : b.keys.card ≤ 2*ys.length := by
  have a := u.shape
  generalize s.reg 7 = w at a
  cases a with
  | empty => simp
  | live m => exact m.card_le

theorem Pair.size (u : Pair s xs ys p q a b f) : s.size ≤ f.keys.card+2*(xs.length+ys.length) := by
  have h := u.main.size_le
  rw [rows_union_card u.dis] at h
  have := u.side.card
  omega

def exchange (i j : Fin 32) : Micro := .seqList [.copy i 6,.copy j i,.copy 6 j]
def flipStep : Micro := .seqList [exchange 0 7, exchange 24 8, exchange 25 9, exchange 26 10]

structure Flipped (s t : Mem) : Prop where
  heap : t.heap = s.heap
  root : t.reg 0 = s.reg 7
  left : t.reg 24 = s.reg 8
  right : t.reg 25 = s.reg 9
  count : t.reg 26 = s.reg 10
  back : t.reg 7 = s.reg 0
  first : t.reg 8 = s.reg 24
  last : t.reg 9 = s.reg 25
  len : t.reg 10 = s.reg 26
  keep : ∀ i : Fin 32, i = 2 ∨ i = 3 ∨ i = 15 ∨ 27 ≤ i.val → t.reg i = s.reg i

theorem flip_runs (s : Mem) :
    ∃ t, (flipStep.toRoutine 27).Runs s t 23 s.size ∧ Flipped s t := by
  have ex : ∃ t, flipStep.exec s = some t ∧ Flipped s t := by
    simp only [flipStep,exchange,Step.seqList,Step.exec,Option.bind_some,Option.some.injEq]
    refine ⟨_,rfl,?_⟩
    constructor
    all_goals simp +decide [Store.put]
    intro i hi
    repeat rw [Function.update_of_ne (by omega)]
  obtain ⟨t,ev,rel⟩ := ex
  exact ⟨t,(Step.sound _ _ ev).1,rel⟩

theorem flipHeap (eq : s.heap = a ∪ (b ∪ f)) (d : a.Disjoint (b ∪ f)) (e : b.Disjoint f) :
    s.heap = b ∪ (a ∪ f) ∧ b.Disjoint (a ∪ f) ∧ a.Disjoint f := by
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp d
  exact ⟨by rw [eq,←Finmap.union_assoc,Finmap.union_comm_of_disjoint ab,Finmap.union_assoc],
    (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ ab,e⟩,af⟩

theorem Pair.flip (u : Pair s xs ys p q a b f) (n : s.reg 10 = num ys.length) (k : Flipped s t) :
    Pair t ys xs q p b a f ∧ t.reg 10 = num xs.length := by
  obtain ⟨eq,d,e⟩ := flipHeap u.main.heap u.main.disj u.dis
  exact ⟨⟨⟨by rw [k.root];exact u.side.shape,k.heap.trans eq,d,k.left.trans u.side.left,
    k.right.trans u.side.right,k.count.trans n,(k.keep 27 (by decide)).trans u.main.null,
    (k.keep 28 (by decide)).trans u.main.unit⟩,
    ⟨by rw [k.back];exact u.main.shape,k.first.trans u.main.left,k.last.trans u.main.right⟩,e⟩,
    k.len.trans u.main.count⟩

def pivot (s : Mem) (m : Item) := s.reg 2 = .scalar m.key ∧ s.reg 3 = m.payload
theorem Flipped.pivot {m : Item} (k : Flipped s t) (r : pivot s m) : pivot t m :=
  ⟨(k.keep 2 (by decide)).trans r.1,(k.keep 3 (by decide)).trans r.2⟩

def preserve : List (Fin 32) := [2,3,7,8,9,10,29,15]

theorem retain {code : Code} {w peak : ℕ} {m : Item}
    (run : code.Runs s t w peak) (u : OpenTreeRep t xs p a (b ∪ f))
    (v : Side s.reg ys q b) (dis : b.Disjoint f) (r : pivot s m) :
    ∃ z, Run (protect code preserve) s z (w+32) peak ∧ Pair z xs ys p q a b f ∧
      pivot z m ∧ z.reg 10 = s.reg 10 ∧ z.reg 29 = s.reg 29 ∧ z.reg 15 = s.reg 15 := by
  refine ⟨_,protect_runs preserve (by decide) run,⟨?_,?_,dis⟩,?_,?_,?_,?_⟩
  · refine ⟨?_,u.heap,u.disj,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [overlay,preserve,u.shape,u.left,u.right,u.count,u.null,u.unit]
  · constructor <;> simp +decide [overlay,preserve,v.shape,v.left,v.right]
  all_goals simp +decide [overlay,preserve,pivot,r.1,r.2]

def Output (s : Mem) (l r : Entries) (m : Item) (f : Rows) (z : ℕ) : Prop :=
  s.reg 29 = .scalar 1 ∧ pivot s m ∧ ∃ a b p q, s.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧
    (a ∪ b).Disjoint f ∧ Rep (s.reg 0) (s.reg 24) (s.reg 25) l p a ∧
    Rep (s.reg 7) (s.reg 8) (s.reg 9) r q b ∧ z = scale*(p+q)

theorem Pair.out {m : Item} (u : Pair s xs ys p q a b f) (r : pivot s m)
    (flag : s.reg 29 = .scalar 1) : Output s (values xs) (values ys) m f (scale*(p+q)) := by
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp u.main.disj
  exact ⟨flag,r,a,b,p,q,by rw [u.main.heap,Finmap.union_assoc],ab,
    (Finmap.disjoint_union_left ..).mpr ⟨af,u.dis⟩,SplitterIO.endpoints u.main,u.side.rep,rfl⟩

end DCH.Unified.Merger.Splitter.Full
