module
public import DCH.Unified.Merger.SplitterFast.Machine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


variable {s : Mem} {xs : List Item} {a f : Rows} {p m cost : ℕ}
  {c : ProtectedColoring xs.length} {o : Program} {v : Regs}

def staged (s : Mem) (i : Fin 32) (x : Word) := (s.put 1 x).put i x

theorem stage_eval {e : Expr} {x : Word} {i : Fin 32}
    (g : Eval a v e x) (k : Same s.reg v) (b : World s xs a f p c o cost)
    (iok : 12 ≤ i.val ∧ i.val ≤ 15) :
    (stage e i).exec s = some (staged s i x) ∧ Same (staged s i x).reg v ∧
      World (staged s i x) xs a f p c o cost := by
  refine ⟨?_,?_,b.keep rfl ?_⟩
  · simp [stage,Step.exec,g.exec k b.tree.heap b.tree.null,staged,Store.put]
  · intro j hj
    rw [←k j hj]
    simp at hj
    simp [staged,Store.put,Function.update_of_ne (show j ≠ i by omega),
      Function.update_of_ne (show j ≠ 1 by omega)]
  · intro j hj
    simp at hj
    simp [staged,Store.put,Function.update_of_ne (show j ≠ i by omega),
      Function.update_of_ne (show j ≠ 1 by omega)]

theorem jump_runs {down : Bool} {x y u z : Expr} {X Y : Word} {l r : ℕ}
    (world : World s xs a f p c o cost) (k : Same s.reg v) (live : Live xs a v c m)
    (ex : Eval a v x X) (ey : Eval a v y Y)
    (eu : Eval a v u (ptr xs l)) (ez : Eval a v z (ptr xs r))
    (next : (X = .nil ∧ ∀ i, ¬c.Uncolored i) ∨
        (X ≠ .nil ∧ Location xs a (m+1) l r (mode down) X Y ∧ Guard c l r)) :
    ∃ t, Run (micro (move down x y u z)) s t (move down x y u z).cost s.size ∧
      World t xs a f p c o cost ∧ Result xs a t.reg c m := by
  obtain ⟨h1,k1,b1⟩ := stage_eval (i:=12) ex k world (by decide)
  obtain ⟨h2,k2,b2⟩ := stage_eval (i:=13) ey k1 b1 (by decide)
  obtain ⟨h3,k3,b3⟩ := stage_eval (i:=14) eu k2 b2 (by decide)
  obtain ⟨h4,k4,b4⟩ := stage_eval (i:=15) ez k3 b3 (by decide)
  let d := staged (staged (staged (staged s 12 X) 13 Y) 14 (ptr xs l)) 15 (ptr xs r)
  have dx : d.reg 12 = X := by simp +decide [d,staged,Store.put]
  have dy : d.reg 13 = Y := by simp +decide [d,staged,Store.put]
  have dl : d.reg 14 = ptr xs l := by simp +decide [d,staged,Store.put]
  have dr : d.reg 15 = ptr xs r := by simp [d,staged,Store.put]
  have nil : d.reg 27 = .nil := b4.tree.null
  have eq : (move down x y u z).exec s =
      (if X = .nil then haltStep.exec d else (commit down).exec d) := by
    simp only [move,Step.seqList,Step.exec,h1,h2,h3,h4,Option.bind_some]
    change (if d.reg 12 = d.reg 27 then _ else _) = _
    rw [dx,nil]
  have zero : (move down x y u z).allocs = 0 := by
    simp [move,stage,haltStep,commit,Step.seqList,Step.allocs,Expr.zero]
  rcases next with ⟨zX,cov⟩|⟨ne,loc,guard⟩
  · let t := (d.put 29 .nil).put 21 .nil
    have ev : (move down x y u z).exec s = some t := by rw [eq,ite_eq_left zX];rfl
    refine ⟨t,runMicro ev zero,b4.keep rfl ?_,.inl ⟨?_,.inl ⟨?_,cov,live.same ?_⟩⟩⟩
    · intro i m; simp at m
      change t.reg i = d.reg i
      simp [t,Store.put,Function.update_of_ne (show i ≠ 21 by omega),
        Function.update_of_ne (show i ≠ 29 by omega)]
    · simp +decide [t,Store.put]
    · simp [t,Store.put]
    · intro i m
      have same : d.reg i = v i := k4 i m
      simp at m
      simp [t,Store.put,Function.update_of_ne (show i ≠ 21 by omega),
        Function.update_of_ne (show i ≠ 29 by omega),same]
  · let t := (((((d.put 6 (mode down)).put 7 X).put 8 Y).put 9 (ptr xs l)).put 10
      (ptr xs r)).put 29 (.scalar 1)
    have ev : (move down x y u z).exec s = some t := by
      rw [eq,ite_eq_right ne]
      cases down <;> simp +decide [commit,Step.seqList,Step.exec,Store.put,dx,dy,dl,dr,t,mode]
    refine ⟨t,runMicro ev zero,b4.keep rfl ?_,.inr ⟨by simp [t,Store.put],l,r,?_,?_,?_,guard⟩⟩
    · intro i m
      change t.reg i = d.reg i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [t,Store.put]
    all_goals simp +decide [t,Store.put,loc]
