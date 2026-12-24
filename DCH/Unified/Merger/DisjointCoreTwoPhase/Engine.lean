module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.StageCosts
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
open Fusion

def packAndFuse (side : Bool) : Machine := .seq (port 27) packAllRoutine (fuseAllRoutine side)

def twoPhaseCoreRoutine (side : Bool) : Routine R_tp 10 :=
  .seq (port 27) phaseOneRoutine
    (.seq (port 27) (packAndFuse side) (.seq (port 27) (phaseTwoRoutine side) Cleanup.finish))

def Fusion.Represents (z : SiteData) (j : Job) :=
  j.lo = z.lo ∧ j.hi = z.hi ∧ j.items = z.entries

namespace Engine

structure TapeAt (u : State) (a : Phase.Queue) (f : Heap) (js : List Fusion.Job) : Prop where
  rows : ∃ h, Tape h (saved u (cell 25)) js ∧ Split u.heap h f
  paths : ∀ j ∈ js, Job.ready j f
  transfer : credit js ≤ archiveReserve a.done

structure Fused (side : Bool) (v : State) (f : Heap) (js : List Fusion.Job) (xs ys : List SiteData) : Prop where
  cells : Made side f .nil .nil js v.heap xs ys
  stop : v.reg (port 0) = .nil
  worklist : v.reg (port 1) = front (ys.reverse.map SiteData.addr)
  chain : saved v (cell 24) = front (xs.reverse.map SiteData.addr)
  zero : saved v (arg 9) = .nil

structure Limits where
  peak : ℕ
  rays : ℕ
  picks : ℕ

structure ScheduleOutput (t : State) (phy : Heap) (pool : Finset Point) (es : Entries)
    (events : List Event) (I J : Inputs) (K G : Finset Point) (L : List Point) : Prop where
  head : (low t).reg 0 = headE events
  stream : LocalSearch.Stream t.heap phy pool es events
  unique : (events.map Event.slot).Nodup
  schedule : ∀ᶠ τ in levels, ScheduleAt events τ (painted τ I K) (painted τ J G)
  small : events.length ≤ 2*L.length+12

def peak (s : State) (one two : Limits) (js : List Fusion.Job) :=
  s.size + C_tp_space * (volume js + (one.peak - s.size) + (two.peak - s.size))

theorem peak_le (s : State) (one two : Limits) (js : List Fusion.Job) :
    max one.peak (max (one.peak + space js) two.peak) ≤ peak s one two js := by
  have := (fusion_bounds js).2
  unfold peak C_tp_space
  omega

structure Trace (side : Bool) (s t : State) (xs : List SiteData) (one two : Limits)
    (I J : Inputs) (K G : Finset Point) (L : List Point) (work : ℕ)
    (js : List Fusion.Job) (a b : Phase.Queue) (zs : List SiteData) (m : ℕ) (raw : List Event) : Prop where
  stages : ∃ u v w f ys i j k frame phy pool es,
    phaseOneRoutine.Runs s u i one.peak ∧ (packAndFuse side).Runs u v j (u.size + space js) ∧
    (phaseTwoRoutine side).Runs v w (k+16) two.peak ∧ Cleanup.finish.Runs w t (Cleanup.cost m raw.length) w.size ∧
    work = i+1+(j+1+(k+16+1+Cleanup.cost m raw.length)) ∧
    PhaseResult s u xs a one.rays one.picks i ∧ (∃ y, packAllRoutine.Runs u y (110*js.length+3) u.size ∧ TapeAt y a f js) ∧
    Fused side v f js zs ys ∧
    PhaseResult (candidates side v) w ys.reverse b two.rays two.picks k ∧
    Cleanup.Pending w frame phy m pool es raw I J K G ∧
    ScheduleOutput t phy pool es (Emit.collect raw []) I J K G L ∧
    (low t).reg 8 = .nil ∧ (low t).reg 9 = saved w (cell 33) ∧
    t.size + raw.length + m = w.size + (Emit.collect raw []).length ∧
    ∀ i ∉ raw.map Event.slot, t.heap.lookup i = frame.lookup i
  bill : work + archiveReserve zs.reverse + archiveReserve b.done +
      extra_core*(a.picked+b.picked) ≤ archiveReserve xs + effort xs js a b m raw.length

  packed : a.done.reverse.Forall₂ Fusion.Represents js

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
