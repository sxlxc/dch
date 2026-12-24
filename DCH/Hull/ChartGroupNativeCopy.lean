module

public import DCH.Hull.ChartGroupNativeCons
import Mathlib.Tactic

/-! Walk the counted hull through forward links. Each loop iteration costs 19 ticks, including the branch. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

theorem copyLoop_runs (s : Registers) (test : Test s)
    (src : Stream d s.heap (s.reg 12) ps) (stk : Stream d s.heap (s.reg 2) acc) :
    ∃t,copyLoop.Runs s t (19*ps.length+1) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Kept s t ∧ Stream d t.heap (t.reg 2) (ps.reverse++acc) := by
  induction ps generalizing s acc with
  | nil =>
    have done_ : active.target s=some false := by
      rw [test.ok,show s.reg 12=.nil from src];rfl
    exact ⟨s,Routine.while_done done_,Extends.refl _,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,stk⟩
  | cons x ps ih =>
    obtain ⟨a,v,ptr,hit,base,point,tail⟩ := src
    have go : active.target s=some true := by rw [test.ok,ptr];rfl
    obtain ⟨run,ext,rd,next,top,keep,check⟩ := onePoint_runs s ptr hit test.limit
    let u := pushed s v
    have rest : Stream d u.heap (u.reg 12) ps := by rw [next];exact tail.more ext
    have now : Stream d u.heap (u.reg 2) (x::acc) :=
      ⟨_,_,top,rd,base,point.more ext,stk.more ext⟩
    obtain ⟨t,loop,growth,held,output⟩ := ih u check rest now
    have full := Routine.while_step (reg:=11) go run loop
    have := run.output_size
    refine ⟨t,full.mono ?_ ?_,ext.trans growth,keep.trans held,?_⟩
    · rw [List.length_cons];omega
    · dsimp only [u];rw [List.length_cons];omega
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using output

def openRoot : Fragment := .seq (.atom (.read 8 1 12)) checkRank
def readRoot : Controller := .seq 11 (openRoot.code 11) copyLoop

theorem readRoot_runs (s : Registers) (limit : s.reg 20=.nil)
    (root : PointsTo d s.heap (s.reg 8) l) (stk : Stream d s.heap (s.reg 2) acc) :
    let ps := UpperChain l.lines
    ∃t,readRoot.Runs s t (19*ps.length+9) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Kept s t ∧ Stream d t.heap (t.reg 2) (ps.reverse++acc) := by
  obtain ⟨a,v,ptr,rd,data⟩ := root.stream
  let u := marked (s.put 12 (v 1))
  have ev : openRoot.exec s=some u := by
    simp [openRoot,Script.exec,Atom.exec,ptr,rd,mark_ok,u]
  have keep : Kept s u := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,loop,ext,held,output⟩ := copyLoop_runs u ⟨limit,rfl,rfl⟩ data stk
  have full := Routine.seq_runs 11 (openRoot.sound 11 ev).1 loop
  exact ⟨t,full.mono (by rw [show openRoot.cost=6 from rfl];omega) (max_le (Nat.le_add_right ..) le_rfl),ext,keep.trans held,output⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
