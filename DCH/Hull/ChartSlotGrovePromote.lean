module

public import DCH.Hull.ChartSlotGroveBuild
public import DCH.Hull.ChartSlotDelayedPromote
import Mathlib.Tactic

/-! The report records and the newly promoted block name the same recursive forest. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Lift Lift.Delayed Kinetic.Tournament
variable {m : Rows 6} {h a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {stop_ : Word} {events : List (Outer.Birth rep)} {js : List ℕ} {s : Registers}
open Arena (front)

theorem saved_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (step : Visit hs m tab cache j a ids seed event rs) (same : Lift.Balance.EvenInputs event) (old : Over m s.heap)
    (ptr : s.reg 12=.ptr a) (source : Rooted hs ranks d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,StoredAt hs ranks d s.heap (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t,(defer (build.bank 4)).Runs (rememberState s) t (210*cost) (s.size+2*2^j+3*cost) ∧
      Extends s.heap t.heap ∧ Rooted hs ranks d t.heap (t.reg 13) event.output ∧
      t.reg 20=s.reg 20 ∧ t.reg 21=.ptr a ∧ t.reg 22=s.reg 4 ∧ t.reg 23=s.reg 23 := by
  let r := rememberState s
  obtain ⟨v,_,run,_,_,ext,value⟩ := Grove.on_heap hs r.base step same old ptr source entries
  rw [defer_bank]
  have bank := (defer build).bank_runs r.extra run
  rw [Store.extend_base] at bank
  have saved (i : Fin 4) :
      (v.extend r.extra).reg (Fin.natAdd 20 i)=r.extra i := by
    simp [Store.extend,Fin.addCases_right]
  exact ⟨v.extend r.extra,bank,ext,value,saved 0,(saved 1).trans ptr,saved 2,saved 3⟩

theorem promote_runs (hs : Merger.Spec op rep φ C) (s : Registers)
    (step : Visit hs m tab cache j a ids seed event rs) (same : Lift.Balance.EvenInputs event) (old : Over m s.heap)
    (ports : Group.Native.At s (a::ids) stop_) (source : Rooted hs ranks d s.heap (s.reg 4) seed)
    (entries : ∀r∈rs,StoredAt hs ranks d s.heap (content m tab r) (cache.get r)) :
    ∃t,(defer promote).Runs s t (210*charge hs event-2) (s.size+3*charge hs event) ∧
      Extends s.heap t.heap ∧ Rooted hs ranks d t.heap (t.reg 4) event.output ∧
      Group.Native.At t ids stop_ ∧ ItemAt hs d t.heap event (s.reg 23) (t.reg 23) := by
  obtain ⟨v,build_,ext,dest,lim,ptr,first_,prev⟩ :=
    Grove.saved_runs hs s step same old ports.next source entries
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

  have rank := rank_of old step.chain (fun i hi => (entries i hi).visible)
  have program_ : defer promote = Routine.seq 11 (Group.Native.remember.code 11)
      (Routine.seq 11 (defer (build.bank 4)) Group.Native.publish) := by
    change defer (Routine.seq 11 (Group.Native.remember.code 11) (.seq 11 (build.bank 4) Group.Native.publish))=_
    rw [defer_seq,defer_eq (RecordFields.script_effect true Group.Native.remember 11),defer_seq,
      defer_eq growing_publish]
  rw [program_]
  refine ⟨stamped v z,full.mono ?_ ?_,all_,?_,cur,step.valid,
    Group.Native.fresh v,v.reg 21,s.reg 4,v.reg 13,Slot.first tab.addr rs,seed,rs.map cache.get,
    now,data,step.inputs,(source.more all_).visible,rank.more all_,(dest.more more_).visible⟩
  · unfold charge
    have pos : 0<event.inputs.length := by rw [size];positivity
    omega
  · have := build_.output_size
    unfold charge
    have pos : 0<event.inputs.length := by rw [size];positivity
    omega
  · rw [src];exact dest.more more_


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
