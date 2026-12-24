module

public import DCH.Unified.Merger.PointerBridgeSearch.Select
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

def current (side : Bool) : R := if side then 1 else 0
def bound (side upper : Bool) : R :=
  if side then (if upper then 7 else 6) else (if upper then 5 else 4)

structure AtWindow (s : Mem) (side : Bool) (addr : ℕ → ℕ) (n : ℕ) (w : Window) : Prop where
  ptr : s.reg (current side) = .ptr (addr w.atIndex)
  limits : ∀ d, s.reg (bound side d) = linkWord addr (fence w n d)

theorem AtWindow.of_ptrs {s : Mem} {side addr n w}
    (pc : s.reg (current side) = .ptr (addr w.atIndex))
    (lo : s.reg (bound side false) = (PtrWindow.ofWindow addr n w).loPtr)
    (hi : s.reg (bound side true) = (PtrWindow.ofWindow addr n w).hiPtr) :
    AtWindow s side addr n w := by
  refine ⟨pc, ?_⟩
  intro d
  cases d <;> simp only [lo,hi,fence,PtrWindow.ofWindow,Bool.false_eq_true,↓reduceIte]
    <;> split_ifs <;> rfl

theorem pick_move {h addr C jump} (hc : PtrChainStored h addr C jump)
    (w : Window) (d : Bool) (hw : w.Inside w.atIndex) (hn : w.hi ≤ C.length)
    {goal : ℕ} (hg : w.Inside goal) (hd : if d then w.atIndex < goal else goal < w.atIndex) :
    pick addr d (ptrRow addr C jump w.atIndex (hop d)) (jump w.atIndex d)
      (fence w C.length d) =
      .ptr (addr (w.move d (jump w.atIndex d)).atIndex) := by
  have hi := hw.2.trans_le hn
  obtain ⟨_,_⟩ := hg
  have valid := hc.directed w.atIndex hi d
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at hd
  · change pick addr false (if w.atIndex = 0 then .nil else .ptr (addr (w.atIndex-1))) _ _ = _
    cases e : jump w.atIndex false with
    | none => simp [Window.move,pick,show w.atIndex ≠ 0 by omega]
    | some j =>
      obtain ⟨_,hj⟩ := valid j e
      simp only [Bool.false_eq_true,↓reduceIte] at hj
      simp [Window.move,pick,fence,show w.atIndex ≠ 0 by omega,hj]
      split_ifs <;> simp [beforeFence] <;> intros <;> omega
  · change pick addr true (if w.atIndex+1 = C.length then .nil else .ptr (addr (w.atIndex+1))) _ _ = _
    cases e : jump w.atIndex true with
    | none => simp [Window.move,pick,show w.atIndex+1 ≠ C.length by omega]
    | some j =>
      obtain ⟨hj,hlt⟩ := valid j e
      simp only [↓reduceIte] at hlt
      simp [Window.move,pick,fence,show w.atIndex+1 ≠ C.length by omega,hlt]
      split_ifs <;> simp [beforeFence] <;> intros <;> omega

def ptrMove (side d : Bool) : Code :=
  seq (lift (rCopy (current side) (bound side (!d))))
    (seq (lift (rRead (current side) (bypass d) 14))
      (seq (select d (current side) (bound side d)) (lift (rCopy 14 (current side)))))

def moveClock := selectClock + 6

def Preserved (s t : Mem) (side : Bool) :=
  ∀ r : R, r ≠ current side → r ≠ bound side false → r ≠ bound side true →
    r ≠ 14 → r ≠ 15 → t.reg r = s.reg r

theorem ptrMove_runs {s : Mem} {addr C jump} (hc : PtrChainStored s.heap addr C jump)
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
  have second := bank (rRead_runs a (current side) (bypass d) 14 pa (hc.nodeRow _ hi))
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
  obtain ⟨u,run,heap,chosen,save⟩ := select_runs (s:=v) hc ord d (current side)
    (bound side d) _ hi _ hb pv pf can vn vl ct
  rw [pick_move hc w d hw hn hg hd] at chosen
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

end DCH.Unified.Merger.PointerBridgeSearch
end
