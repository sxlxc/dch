module
public import DCH.Unified.Merger.SplitterFast.Open
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

structure Pair (s : Mem) (xs ys : List Item) (p q : ℕ) (a b f : Rows) : Prop where
  main : Ready s xs p a (b ∪ f)
  side : Side s.reg ys q b
  dis : b.Disjoint f

variable {s t : Mem} {xs ys : List Item} {p q : ℕ} {a b f : Rows}

theorem Pair.size (u : Pair s xs ys p q a b f) : s.size ≤ f.keys.card+2*(xs.length+ys.length) := by
  have h := u.main.size_le
  rw [rows_union_card u.dis] at h
  have := u.side.card
  omega

theorem Pair.flip (u : Pair s xs ys p q a b f) (k : Flipped s t) :
    Pair t ys xs q p b a f := by
  obtain ⟨eq,d,e⟩ := flipHeap u.main.heap u.main.disj u.dis
  exact ⟨⟨by rw [k.root];exact u.side.shape,k.heap.trans eq,d,k.left.trans u.side.left,
    k.right.trans u.side.right,(k.keep 27 (by decide)).trans u.main.null,
    (k.keep 28 (by decide)).trans u.main.unit⟩,
    ⟨by rw [k.back];exact u.main.shape,k.first.trans u.main.left,k.last.trans u.main.right⟩,e⟩

theorem retain {code : Code} {w peak : ℕ} {m : Item}
    (run : code.Runs s t w peak) (u : Ready t xs p a (b ∪ f))
    (v : Side s.reg ys q b) (dis : b.Disjoint f) (r : pivot s m) :
    ∃ z, Run (protect code preserve) s z (w+32) peak ∧ Pair z xs ys p q a b f ∧
      pivot z m ∧ z.reg 10 = s.reg 10 ∧ z.reg 29 = s.reg 29 ∧ z.reg 15 = s.reg 15 := by
  refine ⟨_,protect_runs preserve (by decide) run,⟨?_,?_,dis⟩,?_,?_,?_,?_⟩
  · refine ⟨?_,u.heap,u.disj,?_,?_,?_,?_⟩ <;>
      simp +decide [overlay,preserve,u.shape,u.left,u.right,u.null,u.unit]
  · constructor <;> simp +decide [overlay,preserve,v.shape,v.left,v.right]
  all_goals simp +decide [overlay,preserve,pivot,r.1,r.2]

theorem Pair.out {m : Item} (u : Pair s xs ys p q a b f) (r : pivot s m)
    (flag : s.reg 29 = .scalar 1) : Output s (values xs) (values ys) m f (scale*(p+q)) := by
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp u.main.disj
  exact ⟨flag,r,a,b,p,q,by rw [u.main.heap,Finmap.union_assoc],ab,
    (Finmap.disjoint_union_left ..).mpr ⟨af,u.dis⟩,u.main.rep,u.side.rep,rfl⟩
