module
public import DCH.Unified.Merger.DisjointCoreCreate.AnchorPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate
namespace Back
def test : Micro := .seqList [.read 0 2 7,.copy 0 8,.read 0 3 0,
  .read 7 0 9,.read 5 0 10,.read 7 1 11,.read 5 1 12,.read 7 2 13,.read 5 2 14,
  .ifEq 9 10 (.ifEq 11 12 (.ifEq 13 14 (.clear 6) .skip) .skip) .skip]

def seek : TieBookWrapper.Code := repeatWhileNeq 6 4 8 (test.toRoutine 8)

structure Fixed (s t : Mem) : Prop where
  heap : t.heap = s.heap
  keep : ∀ j : Fin 16, 1 ≤ j.val → j.val ≤ 5 → t.reg j = s.reg j

variable {s t u : Mem} {v : Loc} {prev : Word} {a : ℕ} {p : TaggedPoint}

theorem Fixed.trans (e : Fixed s t) (f : Fixed t u) : Fixed s u :=
  ⟨f.heap.trans e.heap,fun j l r => (f.keep j l r).trans (e.keep j l r)⟩

theorem Fixed.size (e : Fixed s t) : t.size = s.size := by rw [Store.size,e.heap];rfl

theorem test_runs (src : Payload.Source s.heap v prev) (cur : s.reg 0 = .ptr v.addr)
    (ptr : s.reg 5 = .ptr a) (row : TaggedPointRow s.heap a p) :
    ∃ t, (test.toRoutine 8).Runs s t 26 s.size ∧ Fixed s t ∧ t.reg 0 = prev ∧ t.reg 8 = .ptr v.addr ∧
      t.reg 7 = .ptr v.cache ∧ t.reg 6 = if v.point = p then .nil else s.reg 6 := by
  obtain ⟨⟨r,rd,c,n⟩,hq⟩ := src
  let q := cacheRow v
  have x : q 0 = .scalar v.point.pt.1 := rfl
  have y : q 1 = .scalar v.point.pt.2 := rfl
  have z : q 2 = .scalar v.point.tag.code := rfl
  obtain ⟨b,hb,X,Y,Z⟩ := row
  let w := ((((((((s.put 7 (.ptr v.cache)).put 8 (.ptr v.addr)).put 0 prev).put 9 (q 0)).put 10
    (b 0)).put 11 (q 1)).put 12 (b 1)).put 13 (q 2)).put 14 (b 2)
  change s.heap.lookup v.cache = some q at hq
  have eq : v.point = p ↔ q 0 = b 0 ∧ q 1 = b 1 ∧ q 2 = b 2 := by
    simp only [x,y,z,X,Y,Z,Word.scalar.injEq,Nat.cast_inj]
    constructor
    · intro e;rw [e];simp
    rintro ⟨l,r,t⟩
    have pt := Prod.ext l r
    have tag := Tag.code_injective t
    generalize v.point = m at pt tag ⊢
    cases m;cases p;simp_all only
  by_cases e : v.point = p
  · obtain ⟨l,d,g⟩ := eq.mp e
    have ev : test.exec s = some (w.put 6 .nil) := by
      simp +decide [test,Step.seqList,Step.exec,Store.put,w,cur,rd,c,n,hq,ptr,hb,l,d,g]
    refine ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,⟨rfl,?_⟩,?_,?_,?_,?_⟩
    · intro j lo hi;fin_cases j <;> first | rfl | contradiction
    all_goals simp +decide [w,Store.put,e]
  have ev : test.exec s = some w := by
    have no := mt eq.mpr e
    simp +decide [test,Step.seqList,Step.exec,Store.put,w,cur,rd,c,n,hq,ptr,hb]
    exact fun l d g => (no ⟨l,d,g⟩).elim
  refine ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,⟨rfl,?_⟩,?_,?_,?_,?_⟩
  · intro j lo hi;fin_cases j <;> first | rfl | contradiction
  all_goals simp +decide [w,Store.put,e]

end Back
end DCH.Unified.Merger.DisjointCoreCreate
