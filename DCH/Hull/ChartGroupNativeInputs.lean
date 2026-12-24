module

public import DCH.Hull.ChartGroupNativeSlot
import Mathlib.Tactic

/-! Enumerate all the retired hulls, starting with the incoming carry and continuing in slot order. -/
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

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

def vertices (bs : List (Block rep)) := bs.flatMap (fun x => UpperChain x.lines)

theorem vertices_cons (l : Block rep) (bs : List (Block rep)) :
    vertices (l::bs)=UpperChain l.lines++vertices bs := by simp [vertices]

theorem slotsLoop_runs (s : Registers) (limit : s.reg 20=.nil)
    (test : active.target s=some (decide (s.reg 3≠.nil)))
    (src : Rank d s.heap (s.reg 3) bs) (stk : Stream d s.heap (s.reg 2) acc) :
    let ps := vertices bs
    ∃t,slotsLoop.Runs s t (19*ps.length+23*bs.length+1) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Held s t ∧ Stream d t.heap (t.reg 2) (ps.reverse++acc) := by
  induction bs generalizing s acc with
  | nil =>
    have done_ : active.target s=some false := by
      rw [test,show s.reg 3=.nil from src];rfl
    exact ⟨s,Routine.while_done done_,Extends.refl _,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,stk⟩
  | cons x bs ih =>
    have go : active.target s=some true := by
      obtain ⟨a,_,ptr,_⟩ := src
      rw [test,ptr];rfl
    obtain ⟨u,run,ext,kept,data,tail,next⟩ := slotRows_runs s limit src stk
    obtain ⟨t,loop,growth,held,output⟩ := ih u (kept.limit.trans limit) next tail data
    have full := Routine.while_step (reg:=11) go run loop
    have := run.output_size
    dsimp only
    rw [vertices_cons,List.length_append,List.length_cons,List.reverse_append,List.append_assoc]
    exact ⟨t,full.mono (by omega) (by omega),ext.trans growth,kept.trans held,output⟩

def inputs : Controller := .seq 11 readRoot (.seq 11 ((flagAt 3).code 11) slotsLoop)

theorem inputs_runs (s : Registers) (limit : s.reg 20=.nil)
    (src : PointsTo d s.heap (s.reg 8) seed)
    (tail : Rank d s.heap (s.reg 3) bs) (nil : s.reg 2=.nil) :
    let ps := vertices (seed::bs)
    ∃t,inputs.Runs s t (19*ps.length+23*bs.length+18) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Held s t ∧ Stream d t.heap (t.reg 2) ps.reverse := by
  obtain ⟨u,run,ext,keep,data⟩ := readRoot_runs (acc:=[]) s limit src nil
  obtain ⟨mark,_,held,ok⟩ := flagAt_runs u 3 (keep.limit.trans limit)
  have more : Rank d u.heap (u.reg 3) bs := by rw [keep.rank];exact tail.more ext
  obtain ⟨t,loop,growth,rest,output⟩ :=
    slotsLoop_runs (flagged 3 u) (keep.limit.trans limit) ok more data
  have full := Routine.seq_runs 11 run (Routine.seq_runs 11 mark loop)
  have := run.output_size
  dsimp only
  rw [vertices_cons,List.length_append,List.reverse_append]
  rw [List.append_nil] at output
  refine ⟨t,full.mono (by omega) ?_,ext.trans growth,keep.held.trans (held.held.trans rest),output⟩
  change max _ (max _ (u.size+_))≤_
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
