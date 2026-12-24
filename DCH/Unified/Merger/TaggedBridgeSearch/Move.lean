module

public import DCH.Unified.Merger.TaggedBridgeSearch.Select
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open PerturbCmp (activePool decidePred polyCmpX predClock)
open CertRefine MergerInit.Machine
theorem ptrMove_tagged_runs {s : Mem} {addr C jump} {tag : ℕ → Word}
    (hc : PtrChainTagged s.heap addr tag ⟨C,jump⟩)
    (ord : OrderedX C) {side : Bool} {w : Window} (pos : AtWindow s side addr C.length w)
    (d : Bool) (hw : w.Inside w.atIndex) (hn : w.hi ≤ C.length)
    {goal : ℕ} (hg : w.Inside goal) (hd : if d then w.atIndex < goal else goal < w.atIndex)
    (nil : s.reg 9 = .nil) (lt : s.reg 8 = value .lt) :
    ∃ t, Run (ptrMove side d) s t moveClock s.size ∧ t.heap = s.heap ∧
      AtWindow t side addr C.length (w.move d (jump w.atIndex d)) ∧ Preserved s t side := by
  have hi := hw.2.trans_le hn
  have sep (b : Bool) : current side ≠ bound side b := by cases side <;> cases b <;> decide
  have opp : bound side d ≠ bound side (!d) := by cases side <;> cases d <;> decide
  have cb : current side ≠ 14 := by cases side <;> decide
  have ct : current side ≠ 15 := by cases side <;> decide
  have bb (b : Bool) : bound side b ≠ 14 := by cases side <;> cases b <;> decide
  have bt (b : Bool) : bound side b ≠ 15 := by cases side <;> cases b <;> decide
  let a := s.put (bound side (!d)) (s.reg (current side))
  let v := a.put 14 (ptrRow addr C jump w.atIndex (bypass d))
  have first := bank (rCopy_runs s (current side) (bound side (!d)))
  have pa : a.reg (current side) = .ptr (addr w.atIndex) := by simp [a,Store.put,sep,pos.ptr]
  have second : Run (lift (rRead (current side) (bypass d) 14)) a v 1 a.size := by
    have run := rRead_runs a (current side) (bypass d) 14 pa (hc.nodeRow _ hi)
    cases d <;> exact bank run
  have pv : v.reg (current side) = .ptr (addr w.atIndex) := by simp [v,Store.put,cb,pa]
  have pf : v.reg (bound side d) = linkWord addr (fence w C.length d) := by
    simp [v,a,Store.put,bb,opp,pos.limits]
  have can : v.reg 14 = linkWord addr (jump w.atIndex d) := by
    simp only [v,Store.put,Function.update_self]
    cases d <;> rfl
  have hb : ∀ j, fence w C.length d = some j → j < C.length := by
    intro j
    have lower := hw.1
    unfold fence
    split_ifs <;> simp <;> intro <;> omega
  have vn : v.reg 9 = .nil := by
    have h : (9:R) ≠ bound side (!d) := by cases side <;> cases d <;> decide
    simp +decide [v,a,Store.put,h,nil]
  have vl : v.reg 8 = value .lt := by
    have h : (8:R) ≠ bound side (!d) := by cases side <;> cases d <;> decide
    simp +decide [v,a,Store.put,h,lt]
  obtain ⟨u,run,heap,chosen,save⟩ := select_tagged_runs (s:=v) hc ord d (current side)
    (bound side d) _ hi _ hb pv pf can vn vl ct
  rw [pick_move hc.erase7 w d hw hn hg hd] at chosen
  have sz : u.size = s.size := congrArg (fun x => x.keys.card) heap
  have go := first.then (second.then (run.then (bank (rCopy_runs u 14 (current side)))))
  change Run _ s _ _ (max s.size (max a.size (max v.size u.size))) at go
  rw [sz,show a.size = s.size from rfl,show v.size = s.size from rfl,max_self,max_self,max_self] at go
  refine ⟨_,go.mono (by unfold moveClock; omega) le_rfl,heap,⟨?_,?_⟩,?_⟩
  · simp [Store.put,chosen]
  · intro b
    simp only [Store.put, Function.update_of_ne (sep b).symm, save _ (bb b) (bt b)]
    by_cases same : b = d
    · subst b
      rw [pf]
      cases d <;> rfl
    · have e : b = !d := by cases b <;> cases d <;> simp_all only [not_true_eq_false,Bool.not_true,Bool.not_false]
      subst b
      simp only [v,a,Store.put,Function.update_of_ne (bb _),Function.update_self,pos.ptr]
      cases d <;> simp [fence,Window.move,linkWord,show w.atIndex ≠ C.length by omega]
  · intro r c l g j k
    have h : r ≠ bound side (!d) := by cases d <;> assumption
    simp [Store.put,c,save r j k,v,a,j,h]

end DCH.Unified.Merger.TaggedBridgeSearch
