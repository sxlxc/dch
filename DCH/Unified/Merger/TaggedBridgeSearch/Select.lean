module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open PerturbCmp (activePool decidePred polyCmpX predClock)
open CertRefine MergerInit.Machine

/-- The fallback read sees just the original adjacency word. -/
theorem readHop {h addr tag C jump i} (hc : PtrChainTagged h addr tag ⟨C,jump⟩)
    (hi : i < C.length) (d : Bool) (s : Mem) (cur : R)
    (pc : s.reg cur = .ptr (addr i)) (heap : s.heap = h := by rfl) :
    (rRead cur (hop d) 14).Runs s (s.put 14 (ptrRow addr C jump i (hop d))) 1 s.size := by
  subst h
  have run := rRead_runs s cur (hop d) 14 pc (hc.nodeRow i hi)
  cases d <;> exact run

theorem select_tagged_runs {s : Mem} {addr : ℕ → ℕ} {C : SymSearchChain} {jump : Links}
    {tag : ℕ → Word} (hc : PtrChainTagged s.heap addr tag ⟨C,jump⟩) (ord : OrderedX C)
    (d : Bool) (cur far : R) (i : ℕ) (hi : i < C.length) (b : Option ℕ)
    (hb : ∀ j, b = some j → j < C.length)
    (pc : s.reg cur = .ptr (addr i)) (pf : s.reg far = linkWord addr b)
    (can : s.reg 14 = linkWord addr (jump i d))
    (nil : s.reg 9 = .nil) (lt : s.reg 8 = value .lt)
    (safe : cur ≠ 15) :
    ∃ t, Run (select d cur far) s t selectClock s.size ∧ t.heap = s.heap ∧
      t.reg 14 = pick addr d (ptrRow addr C jump i (hop d)) (jump i d) b ∧
      ∀ r : R, r ≠ 14 → r ≠ 15 → t.reg r = s.reg r := by
  have rd := bank (readHop hc hi d s cur pc)
  have keep := bank (rCopy_runs s 14 14)
  unfold select
  dsimp only
  cases e : jump i d with
  | none =>
    rw [e] at can
    refine ⟨_, (yes (can.trans nil.symm) rd).mono ?_ le_rfl, rfl, ?_, ?_⟩
    · unfold selectClock; omega
    · simp [Store.put,pick]
    · intro r h _; simp [Store.put,h]
  | some j =>
    rw [e] at can
    have hn : s.reg 14 ≠ s.reg 9 := by simp [can,nil,linkWord]
    cases b with
    | none =>
      refine ⟨_, (no hn (yes (pf.trans nil.symm) keep)).mono ?_ le_rfl, rfl, ?_, ?_⟩
      · unfold selectClock; omega
      · simp [Store.put,can,pick,linkWord]
      · intro r h _; simp [Store.put]
    | some k =>
      have nf : s.reg far ≠ s.reg 9 := by simp [pf,nil,linkWord]
      have hj := (hc.directed i hi d j e).1
      have hk := hb k rfl
      have pj : point s.heap (s.reg 14) (C.node j).point := ⟨_,can,hc.pointRow hj⟩
      have pk : point s.heap (s.reg far) (C.node k).point := ⟨_,pf,hc.pointRow hk⟩
      let o := if d then PerturbBridge.cmp (C.node j).point (C.node k).point
        else PerturbBridge.cmp (C.node k).point (C.node j).point
      let u := s.put 15 (value o)
      have cmp : Run (if d then compareX 14 far 15 else compareX far 14 15)
          s u (predClock polyCmpX+15) s.size := by
        cases d
        · exact compareX_runs 15 pk pj
        · exact compareX_runs 15 pj pk
      have test : u.reg 15 = u.reg 8 ↔ beforeFence d j k := by
        simp +decide [u, Store.put, lt, value_inj]
        cases d
        · exact ord k hk j hj
        · exact ord j hj k hk
      have sz : u.size = s.size := rfl
      by_cases ok : beforeFence d j k
      · have go := cmp.then (yes (test.mpr ok) (q:=lift (rRead cur (hop d) 14))
          (bank (rCopy_runs u 14 14)))
        rw [sz,max_self] at go
        refine ⟨_, (no hn (no nf go)).mono ?_ le_rfl, rfl, ?_, ?_⟩
        · unfold selectClock; omega
        · simp +decide [Store.put,u,can,pick,ok,linkWord]
        · intro r h g; simp [Store.put,u,h,g]
      · have pu : u.reg cur = .ptr (addr i) := by simp [u,Store.put,safe,pc]
        have go := cmp.then (no (mt test.mp ok) (p:=lift (rCopy 14 14))
          (bank (readHop hc hi d u cur pu)))
        rw [sz,max_self] at go
        refine ⟨_, (no hn (no nf go)).mono ?_ le_rfl, rfl, ?_, ?_⟩
        · unfold selectClock; omega
        · simp [Store.put,pick,ok]
        · intro r h g; simp [Store.put,u,h,g]

end DCH.Unified.Merger.TaggedBridgeSearch
