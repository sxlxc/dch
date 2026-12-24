module

public import DCH.Unified.Merger.SiteWorklist.Remainder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open Splitter (OpenTreeRep)

def far (b : Bool) : Micro :=
  .seq (.copy (Ray.boundReg (!b)) 41) (.copy (Ray.endReg (!b)) 42)
def completeWalk (b : Bool) : Code := ifEq 0 33
  (.seq 33 ((far b).toRoutine 33) ((emit b).toRoutine 33))
  (.seq 33 ((resume b).toRoutine 33) ((emit b).toRoutine 33))

def walkAndEmit (b : Bool) := seq (walkStepRoutine b) (embed (completeWalk b))

inductive Emitted (base : Rows 10) (x : Site) (xs ys : List Site) (s t : State)
    (b : Bool) (is : List Item) (q : ℕ) : Prop
  | far (done_ : is = []) (post : Stacks base t xs
      (fragment b s (cut (!b) s) (edge (!b) s)::ys)) : Emitted base x xs ys s t b is q
  | hit (live : is ≠ []) (fresh : freshId s ∉ base)
      (post : Stacks (base.insert (freshId s) (contact s)) t
        (residual b x s is q::xs) (fragment b s (equality s) (cursor s)::ys)) :
      Emitted base x xs ys s t b is q

variable {x : Site} {s : State} {base g f a : Rows 10} {xs ys : List Site}
    {is : List Item} {q : ℕ}

theorem completeWalk_runs (ctx : Context s x.cell) (out : WorklistRep base (s.reg 34) ys g)
    (tail : WorklistRep g (s.reg 32) xs f) (tr : OpenTreeRep (low s) is q a f) (b : Bool) :
    ∃ t, (completeWalk b).Runs s t 79 (s.size+3) ∧ Emitted base x xs ys s t b is q := by
  by_cases end_ : is = []
  · subst is
    obtain ⟨z,_,_,heap⟩ := Splitter.emptyInv tr
    let u := (s.put 41 (cut (!b) s)).put 42 (edge (!b) s)
    have ev : (far b).exec s = some u := by cases b <;> rfl
    have go : ((far b).toRoutine 33).Runs s u 3 s.size := (Step.sound _ _ ev).1
    have tags : Tag s u (cut (!b) s) (edge (!b) s) := by
      refine ⟨rfl,rfl,ctx.nil,?_⟩
      intro i lo hi
      simp [u,Store.put,show i ≠ 41 by omega,show i ≠ 42 by omega]
    have todo : WorklistRep g (u.reg 32) xs u.heap := by
      rw [show u.heap = f from heap];exact tail
    obtain ⟨t,r,post⟩ := emit_runs tags out todo b
    have sz : u.size = s.size := rfl
    exact ⟨t,(ifEq_true (show s.reg 0 = s.reg 33 from z.trans ctx.nil.symm)
      (Routine.seq_runs 33 go r)).mono (by omega) (by omega),.far rfl post⟩
  obtain ⟨i,_,_,root,_⟩ := tr.tree end_
  have ne : s.reg 0 ≠ s.reg 33 := by simp [show s.reg 0 = .ptr i from root,ctx.nil]
  obtain ⟨u,r,tag,n,ar,rem⟩ := resume_runs ctx.nil out tail tr b x
  obtain ⟨t,go,post⟩ := emit_runs tag ar rem b
  have := r.output_size
  exact ⟨t,(ifEq_false ne (Routine.seq_runs 33 r go)).mono le_rfl (by omega),
    .hit end_ n post⟩

end Inversion

end DCH.Unified.Merger.SiteWorklist
