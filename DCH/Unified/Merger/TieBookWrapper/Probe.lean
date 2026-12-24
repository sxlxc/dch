module
public import DCH.Unified.Merger.TieBookWrapper.Detach
public import DCH.Unified.Merger.TieBookWrapper.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {s : Mem} {a f : Heap} {v : Data} {xs : List Point} {w : Word}
  {p : Point} {i j : Fin 16}

def Front (base : Name) (h : Heap) (w : Word) : List Point → Prop
  | [] => w = .nil
  | q::_ => ∃ a r, w = .ptr a ∧ h.lookup a = some r ∧ r 0 = .ptr (base q)

theorem packetFront {ids : List ℕ} (pkt : Packet10 d f w xs ids) (x : Split s.heap a f) :
    Front d.base s.heap w xs := by
  cases xs with
  | nil => cases ids with | nil => exact pkt | cons => contradiction
  | cons q qs =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨ptr,r,l,b,_⟩ := pkt
      exact ⟨i,r,ptr,x.eq ▸ rightRead x.sep l,b⟩

theorem tapeFront (q : Tape v a w xs) (x : Split s.heap a f)
    (base : ∀ q, (v q).base = d.base q) : Front d.base s.heap w xs := by
  cases xs with
  | nil => exact q.nil.1
  | cons p xs =>
    obtain ⟨i,r,e,l,b,_⟩ := q.cons
    exact ⟨i,r,e,x.read l,b.trans (congrArg Word.ptr (base p))⟩

def probe (i j : Fin 16) : Micro := .seqList [.clear 8,.clear 6,.ifEq j 8 .skip
  (.seqList [.read i 0 2,.read j 0 3,.ifEq 2 3 (.copy i 6) .skip])]

theorem probe_runs {r : Row} {k : ℕ} (ptr : s.reg i = .ptr k)
    (l : s.heap.lookup k = some r) (b : r 0 = .ptr (d.base p))
    (front : Front d.base s.heap (s.reg j) xs)
    (inj : ∀ q ∈ xs, d.base p = d.base q → p = q)
    (hi : i = 0 ∨ i = 10) (hj : j = 0 ∨ j = 1) :
    ∃ t, ((probe i j).toRoutine 8).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 5 = s.reg 5 ∧ t.reg 9 = s.reg 9 ∧
      t.reg 10 = s.reg 10 ∧ t.reg 8 = .nil ∧ (t.reg 6 = .nil ↔ xs.head? ≠ some p) := by
  let u := (s.put 8 .nil).put 6 .nil
  cases xs with
  | nil =>
    change s.reg j = .nil at front
    have ev : (probe i j).exec s = some u := by
      rcases hj with rfl|rfl <;> simp +decide [probe,Step.seqList,Step.exec,Store.put,u,front]
    refine ⟨u,(Step.sound _ _ ev).1,rfl,?_⟩
    simp +decide [u,Store.put]
  | cons q qs =>
    obtain ⟨addr,row,e,rd,r0⟩ := front
    let z := (u.put 2 (.ptr (d.base p))).put 3 (.ptr (d.base q))
    by_cases eq : p = q
    · subst q
      let t := z.put 6 (.ptr k)
      have ev : (probe i j).exec s = some t := by
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
        all_goals simp +decide [probe,Step.seqList,Step.exec,Store.put,u,z,t,ptr,l,b,e,rd,r0]
      refine ⟨t,(Step.sound _ _ ev).1,rfl,?_⟩
      simp +decide [u,z,t,Store.put]
    have ne : d.base p ≠ d.base q := fun h => eq (inj q (.head _) h)
    have ev : (probe i j).exec s = some z := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · rw [ptr,Word.ptr.injEq] at e
        subst addr
        exact (ne (Word.ptr.inj (b.symm.trans ((congrFun (Option.some.inj
          (l.symm.trans rd)) 0).trans r0)))).elim
      all_goals simp +decide [probe,Step.seqList,Step.exec,Store.put,u,z,ptr,l,b,e,rd,r0,ne]
    refine ⟨z,(Step.sound _ _ ev).1,rfl,?_⟩
    simp +decide [u,z,Store.put,Ne.symm eq]

end DCH.Unified.Merger.TieBookWrapper
