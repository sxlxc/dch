module
public import DCH.Unified.Merger.DisjointCoreCreate.FindQuad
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

open Bridge MergerInit
namespace Find

def retreat : Micro := .ifEq 9 14 (.copy 4 6) (.copy 5 7)
def decideStep : Micro := .ifEq 10 14 (.ifEq 11 15 (.ifEq 12 15
  (.ifEq 13 14 (.clear 9) retreat) retreat) retreat) retreat

variable {s : Mem} {a u v b : Loc} {x : Data} {d e : Bool}

def change_ (s : Mem) (a u v b : Loc) : Mem :=
  if Rise a u v b then s.put 9 .nil else
    if cmp a.point v.point = .gt then s.put 6 (s.reg 4) else s.put 7 (s.reg 5)

theorem decideExec (res : Results s (a.point,u.point) (v.point,b.point))
    (which : s.reg 9 = value (cmp a.point v.point)) :
    decideStep.exec s = some (change_ s a u v b) := by
  simp only [decideStep,retreat,Step.exec,which,res.pos,res.neg,res.first,res.second,
    res.third,res.fourth,value_inj,change_,Rise,rises,Bool.and_eq_true,beq_iff_eq]
  split_ifs <;> grind

def step := seq (lift (fetch.toRoutine 8)) (seq turns (lift (decideStep.toRoutine 8)))
def stepRate := 4*predClock polyOrient+predClock polyCmpX+130

structure Hit (s : Mem) (a u v b : Loc) : Prop where
  one : s.reg 4 = .ptr a.addr
  two : s.reg 6 = .ptr u.addr
  three : s.reg 5 = .ptr v.addr
  four : s.reg 7 = .ptr b.addr
  end_ : s.reg 9 = s.reg 8

theorem step_runs (ls : ∀ b, Lane x s.heap b) (at_ : At s u b)
    (l : Consecutive (x.lane d) a u) (r : Consecutive (x.lane e) v b) :
    ∃ t, Run step s t stepRate s.size ∧ t.heap = s.heap ∧
      (if Rise a u v b then Hit t a u v b else
        if cmp a.point v.point = .gt then At t a b else At t u v) := by
  obtain ⟨y,one,h,k,j,w,quad⟩ := fetch_runs ls at_ l r
  obtain ⟨z,two,hp,h4,h5,h6,h7,h8,h9,res⟩ := turns_runs (a:=a) (v:=v) quad k
  have three := bank (Step.sound _ 8 (decideExec res h9)).1
  have sz : y.size = s.size := by rw [Store.size,h];rfl
  have sz' : z.size = s.size := by rw [Store.size,hp,h];rfl
  have cost : decideStep.cost ≤ 10 := by decide
  have peak : z.size+decideStep.allocs = z.size := by rw [show decideStep.allocs = 0 by decide,Nat.add_zero]
  refine ⟨_,((bank one).then (two.then three)).mono (by unfold stepRate;omega) (by omega),?_⟩
  have live : z.reg 9 ≠ .nil := by rw [h9];simp [value]
  unfold change_
  split
  · exact ⟨hp.trans h,h4.trans j,h6.trans k.first,h5.trans w,h7.trans k.second,
      (h8.trans k.nil).symm⟩
  split
  · exact ⟨hp.trans h,h4.trans j,h7.trans k.second,h8.trans k.nil,live,res.pos,res.neg⟩
  exact ⟨hp.trans h,h6.trans k.first,h5.trans w,h8.trans k.nil,live,res.pos,res.neg⟩

end Find
end DCH.Unified.Merger.DisjointCoreCreate
