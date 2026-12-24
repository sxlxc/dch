module

public import DCH.Hull.ChartGroupNativeReport
import Mathlib.Tactic

/-! Save one promotion while executing the actual two-level joins.
The descriptor reaches the same old and new roots as the call. -/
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

theorem saved_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (step : Visit hs m tab cache j a ids seed event rs) (old : Over m s.heap)
    (ptr : s.reg 12=.ptr a) (source : PointsTo d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,Live d s.heap (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t,(build.bank 4).Runs (rememberState s) t (210*cost) (s.size+2*2^j+3*cost) ∧
      Extends s.heap t.heap ∧ PointsTo d t.heap (t.reg 13) event.output ∧
      t.reg 20=s.reg 20 ∧ t.reg 21=.ptr a ∧ t.reg 22=s.reg 4 ∧ t.reg 23=s.reg 23 := by
  let r := rememberState s
  obtain ⟨v,run,ext,present,root_⟩ := on_heap hs r.base step old ptr source entries
  have bank := build.bank_runs r.extra run
  rw [Store.extend_base] at bank
  have saved (i : Fin 4) :
      (v.extend r.extra).reg (Fin.natAdd 20 i)=r.extra i := by
    simp [Store.extend,Fin.addCases_right]
  exact ⟨v.extend r.extra,bank,ext,⟨present,root_⟩,saved 0,(saved 1).trans ptr,saved 2,saved 3⟩

theorem promote_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (step : Visit hs m tab cache j a ids seed event rs) (old : Over m s.heap)
    (ports : At s (a::ids) stop_) (source : PointsTo d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,Live d s.heap (content m tab r) (cache.get r)) :
    ∃t,promote.Runs s t (210*charge hs event-2) (s.size+3*charge hs event) ∧
      Extends s.heap t.heap ∧ PointsTo d t.heap (t.reg 4) event.output ∧
      At t ids stop_ ∧ ItemAt hs d t.heap event (s.reg 23) (t.reg 23) := by
  obtain ⟨v,build_,ext,dest,lim,ptr,first_,prev⟩ :=
    saved_runs hs s step old ports.next source entries
  obtain ⟨row,rd,head,_,_,link⟩ := step.header
  obtain ⟨z,hit,rfl⟩ := old.lookup rd
  change z 3=front ids .nil at link
  change z 0=Slot.first tab.addr rs at head
  obtain ⟨write_,more_,data,cur,src,now,_⟩ := publish_runs v ptr (ext _ _ hit) link
  have all_ : Extends s.heap (stamped v z).heap := fun i r h => more_ _ _ (ext i r h)
  have full := Routine.seq_runs 11 (remember_runs s) (Routine.seq_runs 11 build_ write_)
  have size := step.full
  rw [prev,first_,head] at data
  rw [lim,ports.end_] at cur

  have rank := rank_of old step.chain entries
  refine ⟨stamped v z,full.mono ?_ ?_,all_,?_,cur,step.valid,
    fresh v,v.reg 21,s.reg 4,v.reg 13,Slot.first tab.addr rs,seed,rs.map cache.get,
    now,data,step.inputs,source.more all_,rank.more all_,dest.more more_⟩
  · unfold charge
    have pos : 0<event.inputs.length := by rw [size];positivity
    omega
  · have := build_.output_size
    unfold charge
    have pos : 0<event.inputs.length := by rw [size];positivity
    omega
  · rw [src];exact dest.more more_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
