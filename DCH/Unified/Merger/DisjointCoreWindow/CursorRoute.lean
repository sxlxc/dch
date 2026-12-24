module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open FingerTree24Mut (Step)

structure Ends where
  head : Word
  tail : Word
  west : Word
  east : Word

def ranges (s : ArchivePath.State) (b : Bool) : Ends :=
  if b then ⟨s.reg 11,s.reg 12,s.reg 13,s.reg 14⟩ else ⟨s.reg 7,s.reg 8,s.reg 9,s.reg 10⟩

def Stable (s t : ArchivePath.State) :=
  ∀ i, (i.val ≤ 1 ∨ 7 ≤ i.val ∧ i ≠ 22 ∧ i ≠ 23) → t.reg i = s.reg i

variable {s t u : ArchivePath.State}

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  fun i h => (b i h).trans (a i h)

theorem Stable.ranges_eq (a : Stable s t) : ranges t = ranges s := by
  funext b
  unfold ranges
  rw [a 7 (by decide),a 8 (by decide),a 9 (by decide),a 10 (by decide),
      a 11 (by decide),a 12 (by decide),a 13 (by decide),a 14 (by decide)]

def select (b : Bool) : Step 124 10 :=
  if b then .seqList [.copy 11 2,.copy 12 3,.copy 13 22,.copy 14 23]
  else .seqList [.copy 7 2,.copy 8 3,.copy 9 22,.copy 10 23]

def evens : List ℝ := [0,2,4,6,8,10,12,14]
def opposite (w : Word) (xs : List ℝ) := xs.any fun n => decide (w = .scalar n)

theorem opposite_flags (z : SiteData) : opposite z.flags evens = !z.polarity := by
  unfold SiteData.flags
  generalize z.closed = c
  generalize z.polarity = p
  generalize z.leftUsed = l
  generalize z.rightUsed = r
  cases c <;> cases p <;> cases l <;> cases r <;> norm_num [opposite,evens,Bool.toNat]

def decode : List ℝ → Step 124 10
  | [] => select false
  | n::ns => .seq (.const n 6) (.ifEq 5 6 (select true) (decode ns))

structure Picked (s t : ArchivePath.State) (b : Bool) : Prop where
  heap : t.heap = s.heap
  stable : Stable s t
  cur : t.reg 4 = s.reg 4
  ports : Ends.mk (t.reg 2) (t.reg 3) (t.reg 22) (t.reg 23) = ranges s b

theorem select_exec (s : ArchivePath.State) (b : Bool) :
    ∃ t, (select b).exec s = some t ∧ Picked s t b := by
  let e := ranges s b
  refine ⟨(((s.put 2 e.head).put 3 e.tail).put 22 e.west).put 23 e.east,?_,rfl,?_,?_,?_⟩
  · cases b <;> simp +decide [select,Step.seqList,Step.exec,Store.put,e,ranges]
  · intro i h
    simp [Store.put,show i ≠ 2 by omega,show i ≠ 3 by omega,
      show i ≠ 22 by omega,show i ≠ 23 by omega]
  · simp +decide [Store.put]
  simp +decide [Store.put,e]

theorem Picked.before {b : Bool} (p : Picked t u b)
    (same : t.heap = s.heap) (keep : Stable s t) (cur : t.reg 4 = s.reg 4) : Picked s u b :=
  ⟨p.heap.trans same,keep.trans p.stable,p.cur.trans cur,by rw [p.ports,keep.ranges_eq]⟩

theorem decode_exec (xs : List ℝ) (s : ArchivePath.State) :
    ∃ t, (decode xs).exec s = some t ∧ Picked s t (opposite (s.reg 5) xs) := by
  induction xs generalizing s with
  | nil => exact select_exec s false
  | cons n ns ih =>
    let u := s.put 6 (.scalar n)
    have keep : Stable s u := fun i h => Function.update_of_ne (show i ≠ 6 by omega) ..
    by_cases test : s.reg 5 = .scalar n
    · obtain ⟨t,ev,p⟩ := select_exec u true
      refine ⟨t,?_,?_⟩
      · rw [decode,Step.exec,Step.exec,Option.bind_some,Step.exec,
          ite_eq_left (show u.reg 5 = u.reg 6 from test)]
        exact ev
      simp [opposite,test]
      exact p.before rfl keep rfl
    obtain ⟨t,ev,p⟩ := ih u
    refine ⟨t,?_,?_⟩
    · rw [decode,Step.exec,Step.exec,Option.bind_some,Step.exec,
        ite_eq_right (show u.reg 5 ≠ u.reg 6 from test)]
      exact ev
    have eq : opposite (s.reg 5) (n::ns) = opposite (u.reg 5) ns := by
      simp +decide [opposite,u,Store.put,test]
    rw [eq]
    exact p.before rfl keep rfl

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow
