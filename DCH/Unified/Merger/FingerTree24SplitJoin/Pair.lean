module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Separate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a f : Rows} {g : Reg}

def readFlanks : Step R 10 := .seq (.read rItem prevField reg21) (.read rItem nextField rPay)

theorem Cutting.flanks {h : ℕ} (j : Cutting l m r h a f)
    (gm : g rItem = .ptr m.addr) (gr : g rKey = .ptr r.rootAddr)
    (gn : g rNull = .nil) :
    ∃ g', readFlanks.exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧ Handles r m g' ∧
      g' reg21 = optPtr l.allItemAddrs.getLast? ∧ g' rRoot = g rRoot := by
  have dl : DLLAt a (l.allItemAddrs ++ m.addr :: r.allItemAddrs) := by
    simpa [sequenceOf,NTree.allItemAddrs] using j.items
  have pos : 0 < l.allItemAddrs.length := by
    simpa [NTree.allItemAddrs] using List.length_pos_iff.mpr l.inOrder_nonempty
  have idx : l.allItemAddrs.length < (l.allItemAddrs ++ m.addr :: r.allItemAddrs).length := by simp
  obtain ⟨row,hl,hp,hn⟩ := dl _ idx
  have get : (l.allItemAddrs ++ m.addr :: r.allItemAddrs)[l.allItemAddrs.length]'idx = m.addr := by simp
  rw [get] at hl
  rw [List.getElem?_append_left (by omega : l.allItemAddrs.length - 1 < l.allItemAddrs.length),
    ← List.getLast?_eq_getElem?] at hp
  rw [List.getElem?_append_right (by omega : l.allItemAddrs.length ≤ l.allItemAddrs.length+1),
    Nat.add_sub_cancel_left] at hn
  let g1 := Function.update g reg21 (row prevField)
  have p := Step.exec_read rItem prevField reg21 (s := ⟨g,a ∪ f⟩) gm (lookup_union_owned hl)
  have n := Step.exec_read rItem nextField rPay (s := ⟨g1,a ∪ f⟩) gm (lookup_union_owned hl)
  refine ⟨_,Step.exec_seq p n,⟨gm,gr,?_,gn⟩,hp,rfl⟩
  simpa only [Function.update_self,List.getElem?_cons_succ,← List.head?_eq_getElem?] using hn

local macro "upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

theorem loadCutSpines_exec (j : Cutting l m r 0 a f) (io : Handles r m g)
    (gl : g reg21 = optPtr l.allItemAddrs.getLast?) (root : g rRoot = .ptr l.rootAddr) :
    ∃ (g' : Reg) (L : Edge true l 0) (U : Edge false r 0),
      loadSpines.exec ⟨g, a ∪ f⟩ = some ⟨g', a ∪ f⟩ ∧
      Spines L U m g' ∧ g' reg8 ≠ g' rNull := by
  obtain ⟨L, pre, x, lx, ox⟩ := edge_last l
  obtain ⟨U, y, ys, ly, oy⟩ := edge_first r
  obtain ⟨rx, hx, px, _⟩ := (L.stored j.left).2.2 x (by rw [lx]; simp)
  obtain ⟨ry, hy, py, _⟩ := (U.stored j.right).2.2 y (by rw [ly]; simp)
  have gx : g reg21 = .ptr x.addr := by simpa [NTree.allItemAddrs, ox, optPtr] using gl
  have gy : g rPay = .ptr y.addr := by rw [io.gy, NTree.allItemAddrs, oy]; rfl
  let g1 := Function.update g reg5 (rx parentField)
  let g2 := Function.update g1 reg7 (ry parentField)
  let g3 := Function.update g2 reg6 (g2 rItem)
  let g4 := Function.update g3 reg4 (g3 rKey)
  let g5 := Function.update g4 reg8 (g4 rItem)
  have h1 := Step.exec_read reg21 parentField reg5 (s := ⟨g, a ∪ f⟩) gx (lookup_union_owned hx)
  have h2 := Step.exec_read rPay parentField reg7 (s := ⟨g1, a ∪ f⟩)
    (by dsimp only [g1]; upd; exact gy) (lookup_union_owned hy)
  have h3 := Step.exec_copy rItem reg6 (⟨g2, a ∪ f⟩ : Store24)
  have h4 := Step.exec_copy rKey reg4 (⟨g3, a ∪ f⟩ : Store24)
  have h5 := Step.exec_copy rItem reg8 (⟨g4, a ∪ f⟩ : Store24)
  refine ⟨g5, L, U, Step.exec_seq h1 (Step.exec_seq h2 (Step.exec_seq h3 (Step.exec_seq h4 h5))),
    ?_, ?_⟩
  · constructor <;> dsimp only [g5,g4,g3,g2,g1] <;> upd
    exact root
    exact io.gr
    exact io.gm
    exact io.gn
    exact px
    exact py
  · dsimp only [g5,g4,g3,g2,g1]; upd; rw [io.gm, io.gn]; simp



def openPair : Step R 10 := .seq readFlanks loadSpines
def divideItems : Step R 10 := Step.seqList [.copy reg6 rItem,.copy reg4 rKey,readFlanks,sever reg21 rItem]
def pairRoutine : Prog24 := Routine.seq rGuard (openPair.toRoutine rGuard)
  (Routine.seq rGuard cutPairLoop (divideItems.toRoutine rGuard))

def pairCost (h : ℕ) := openPair.cost + 1 + (cutPairCost (h+1) + 1 + divideItems.cost)

theorem pairRoutine_runs (j : Cutting l m r 0 a f)
    (gl : g rRoot = .ptr l.rootAddr) (gm : g rItem = .ptr m.addr)
    (gr : g rKey = .ptr r.rootAddr) (gn : g rNull = .nil) :
    ∃ g' b c, pairRoutine.Runs ⟨g,a ∪ f⟩ ⟨g',b ∪ c ∪ f⟩ (pairCost (min A B)) (a ∪ f).keys.card ∧
      b.Disjoint c ∧ (b ∪ c).Disjoint f ∧
      Tree24Model l.rootAddr l.inOrder l.credit b ∧ Head r m c ∧
      g' rRoot = .ptr l.rootAddr ∧ Handles r m g' ∧ g' reg21 = optPtr l.allItemAddrs.getLast? := by
  obtain ⟨g1,e1,io,last,root⟩ := j.flanks gm gr gn
  obtain ⟨g2,L,U,e2,sp,go⟩ := loadCutSpines_exec j io last (root.trans gl)
  have init := (openPair.sound rGuard (Step.exec_seq e1 e2)).1
  obtain ⟨z,g3,L',U',run,j',sp'⟩ := cutPairLoop_runs j sp go
  let s : Store24 := ⟨g3,z ∪ f⟩
  let u := s.put rItem (g3 reg6)
  let v := u.put rKey (g3 reg4)
  obtain ⟨g4,e4,io',last',root'⟩ := j'.flanks (g := v.reg) sp'.mid sp'.rroot sp'.null
  have ne : l.allItemAddrs ≠ [] := by simpa [NTree.allItemAddrs] using l.inOrder_nonempty
  have hx := List.getLast?_eq_getLast_of_ne_nil ne
  rw [hx] at last'
  obtain ⟨b,c,cut,d,df,ml,hd⟩ := j'.separate last' io'.gm io'.gn hx
  have ex : divideItems.exec s = some ⟨g4,b ∪ c ∪ f⟩ :=
    Step.exec_seq (Step.exec_copy _ _ s) (Step.exec_seq (Step.exec_copy _ _ u) (Step.exec_seq e4 cut))
  have full := Routine.seq_runs rGuard init (Routine.seq_runs rGuard run (divideItems.sound rGuard ex).1)
  refine ⟨g4,b,c,full.mono (by simp [pairCost]) ?_,d,df,ml,hd,root'.trans sp'.lroot,io',by rw [hx]; exact last'⟩
  have ke : z.keys = a.keys := j'.keys.trans j.keys.symm
  have h₁ : openPair.allocs = 0 := rfl
  have h₂ : divideItems.allocs = 0 := rfl
  simp [s,Store.size,h₁,h₂,Finmap.keys_union,ke]
