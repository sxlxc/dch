module

public import DCH.Unified.Merger.CertRefine.Probe
public import DCH.Unified.Merger.Splitter.ProbeMachine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Probe
open PointerMachine HeapFrame
open FingerTree24Mut (Step Item)
open scoped Classical

/-- The two sentinels never cause a heap read. -/
def direct : Splitter.Micro :=
  .seq (.clear 2) (.seq (.const 1 3)
    (.ifEq 1 2 (.seq (.const 1 2) (.clear 3)) (.ifEq 1 3 .skip readBits)))

def probeColorRoutine := direct.toRoutine 27

def itemTest (h : Rows 10) (test : Word → Bool × Bool) : Word → Bool × Bool
  | .nil => (true,false)
  | .scalar _ => (false,true)
  | .ptr i => test (((h.lookup i).map (· 9)).getD .nil)

def Ready (h : Rows 10) (test : Word → Bool × Bool) (w : Word) :=
  w = .nil ∨ w = .scalar 1 ∨ ∃ x, Cached test h w x

theorem probeColorRoutine_runs (h : Rows 10) (test : Word → Bool × Bool) :
    Splitter.ReadsColor (Splitter.Scan.Direct h (Ready h test)) probeColorRoutine
      (itemTest h test) 11 := by
  rintro s x ⟨eq,cur,ok⟩
  subst h
  have ev : ∃ t, direct.exec s = some t ∧ t.heap = s.heap ∧
      t.reg 2 = Splitter.bitWord (itemTest s.heap test x).1 ∧
      t.reg 3 = Splitter.bitWord (itemTest s.heap test x).2 ∧
      ∀ j : Fin 32, j.val ≤ 1 ∨ 20 ≤ j.val → t.reg j = s.reg j := by
    let u := (s.put 2 .nil).put 3 (.scalar 1)
    rcases ok with rfl | rfl | ⟨x',i,a,r,rfl,rfl,pt,lk,b,c⟩
    · refine ⟨(u.put 2 (.scalar 1)).put 3 .nil,?_,rfl,?_,?_,?_⟩
      all_goals try simp +decide [direct,Step.exec,Store.put,cur,u,itemTest,Splitter.bitWord]
      intro j m
      simp [show j ≠ 2 by omega,show j ≠ 3 by omega]
    · refine ⟨u,?_,rfl,?_,?_,?_⟩
      all_goals try simp +decide [direct,Step.exec,Store.put,cur,u,itemTest,Splitter.bitWord]
      intro j m
      simp [show j ≠ 2 by omega,show j ≠ 3 by omega]
    obtain ⟨v,l,pay⟩ := pt
    change v 9 = .ptr a at pay
    let t := ((u.put 2 (.ptr a)).put 3 (r 6)).put 2 (r 5)
    refine ⟨t,?_,rfl,?_,?_,?_⟩
    · simp +decide [direct,readBits,Step.seqList,Step.exec,Store.put,cur,t,u,l,pay,lk]
    · simp [t,Store.put,b,itemTest,l,pay]
    · simp +decide [t,Store.put,c,itemTest,l,pay]
    intro j m
    have two : j ≠ 2 := by omega
    have three : j ≠ 3 := by omega
    simp [t,u,Store.put,two,three]
  obtain ⟨t,go,rest⟩ := ev
  exact ⟨t,(Step.sound _ _ go).1,rest⟩

theorem leaf_marks {h : Rows 10} {test : Word → Bool × Bool} {xs : List Item}
    {c : ProtectedColoring xs.length} (f : OracleArray.Oracle c)
    (items : ∀ i : Fin xs.length, Splitter.Points h (.ptr xs[i].addr) xs[i].payload ∧
      test xs[i].payload = c.inspect (i.val+1)) :
    ∀ i, itemTest h test (Splitter.leafAddr xs i) = f.read i := by
  intro i
  rw [f.correct]
  by_cases z : i = 0
  · subst i; simp [Splitter.leafAddr,itemTest,ProtectedColoring.inspect]
  by_cases hi : i ≤ xs.length
  · rw [Splitter.leafAddr_item (by omega) hi]
    obtain ⟨⟨v,l,pay⟩,eq⟩ := items ⟨i-1,by omega⟩
    change h.lookup xs[i-1].addr = some v at l
    change v 9 = xs[i-1].payload at pay
    simpa [itemTest,l,pay,show i-1+1 = i by omega] using eq
  have red : ¬ i ≤ c.redEnd.val := by omega
  have blue : c.beforeBlue.val < i := by omega
  simp [Splitter.leafAddr,z,List.getElem?_eq_none (show xs.length ≤ i-1 by omega),
    itemTest,ProtectedColoring.inspect,red,blue]

theorem query_runs {s : Splitter.Mem} {xs : List Item} {test : Word → Bool × Bool}
    {old new : ProtectedColoring xs.length} {st : OracleArray.State old}
    (linked : Splitter.Scan.Linked s.heap (Ready s.heap test) (s.reg 24)
      (OracleArray.ProbeTree.atState (Splitter.leafAddr xs) st))
    (nil : s.reg 27 = .nil) (hm : old.Shrinks new) (f : OracleArray.Oracle new)
    (items : ∀ i : Fin xs.length, Splitter.Points s.heap (.ptr xs[i].addr) xs[i].payload ∧
      test xs[i].payload = new.inspect (i.val+1)) :
    let q := (st.shrink hm).query f
    ∃ t, (Splitter.queryRoutine probeColorRoutine).Runs s t (56*(2*q.rounds)+3) s.size ∧
      t.heap = s.heap ∧ t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧
      Splitter.QueryReply xs (Ready s.heap test) t q.reply :=
  Splitter.queryRoutine_runs (probeColorRoutine_runs s.heap test) linked nil hm f (leaf_marks f items)

end DCH.Unified.Merger.CertRefine.Probe
