module

public import DCH.Hull.ChartSlotPeelShelterRead
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Loop over the suspended parents with the physical link test, preserving the represented block. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Upward (live checked guard flag_runs reports)
open PointerMachine.RecordFields

def advanceReady : Routine 16 9 := .seq 0 adapt (Upward.flag.code 0)
def loopReady : Routine 16 9 := .repeatWhile live 0 advanceReady
def ascend : Routine 16 9 := .seq 0 (Upward.flag.code 0) loopReady

theorem ascend_growing : Growing ascend :=
  (script_effect true _ _).seq ((adapt_growing.seq (script_effect true _ _) _).loop _ _) _

inductive Ascent (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9) (S : Finset Point) :
    ℕ → Finset Point → Store 16 9 → Store 16 9 → List (Finset Point) → ℕ → ℕ → Prop
  | done {s : Store 16 9} : Ascent hs ranks d p H S 0 S s (checked s) [] 1 0
  | more {J : Rows 9} {n cost coins : ℕ} {w : Word} {bad : List Point}
      {s t u : Store 16 9} {xs : List (Finset Point)} (v : Layer hs ranks d p J)
      (turn : Applied v w (checked s) t bad H)
      (tail : Ascent hs ranks d p H S n v.lines t u xs cost coins) :
      Ascent hs ranks d p H S (n+1) v.chosen.lines s u (v.lines::xs)
        (adaptiveCharge v bad+9+cost) (pendingCredit v.pair+coins)

def Landed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (out : Block rep)
    (node : ℕ) (s : Store 16 9) (rebuilt : Prop) (funds debt : ℕ) :=
  s.reg 8=.nil ∧ Window d p out.lines node s ∧
  ∃fuel,(∃A,InstalledTree hs ranks d s.heap ((BlockState.primary hs).erase out p).ret node A fuel) ∧
  (rebuilt → Revised hs ranks d p s.heap s.heap s.heap node out fuel) ∧ fuel+debt≤funds

variable {bank debt : ℕ} {rebuilt : Prop}

theorem runLoop (ok : Protection hs ranks d p Sound)
    (start : Returning hs ranks d p H node x out n s Sound T bank rebuilt funds debt) :
    ∃t xs work,loopReady.Runs (checked s) t work t.size ∧
      Ascent hs ranks d p H out.lines n T s t xs work bank ∧
      Landed hs ranks d p out node t (n>0 ∨ rebuilt) funds (debt+28000*(reports p xs+n)+7*bank) := by
  induction n generalizing T s bank rebuilt debt with
  | zero =>
    obtain ⟨K,j,z,prior,cash,left,path,pts,win,_,_,edited,_,ready,bill⟩ := start.up
    generalize arg : s.reg 8=ptr at path
    cases path
    subst T
    refine ⟨_,_,_,Routine.while_done ?_,.done,arg,⟨win.header,win.stored⟩,left,?_,?_,by simpa [reports] using bill⟩
    · rw [Upward.guard]; simp [arg]
    · simpa only [InstalledEdit,slice_all] using! edited
    intro h
    simpa only [Revised,slice_all] using! ready (h.resolve_left (by decide))
  | succ n ih =>
    obtain ⟨K,j,z,prior,cash,left,path,pts,win,active,reach,edited,sound,_,bill⟩ := start.up
    generalize arg : s.reg 8=ptr at path
    cases path with
    | more v prev other supply mode lines size top =>
      subst T
      have incoming : Window d p v.chosen.lines v.nodeOf (checked s) :=
        ⟨win.header,win.stored⟩
      have peer_ := start.stableMode v sound prev.track.route.stack.enclosed other
      have known := forecast_ready edited peer_
      obtain ⟨bad,m,run,ret,keep⟩ := adapt_runs (s:=checked s) known mode top arg incoming active mode.1.current
      have call : Applied v _ (checked s) m bad H :=
        ⟨ret,top,prev.track.route.stack.enclosed,active,keep,run⟩
      have after := Returning.retained ok call start.stableMode other supply bill prev lines size reach edited sound
      obtain ⟨t,xs,cost,rest,trace,done_⟩ := ih after
      have go : live.target (checked s)=some true := by
        rw [Upward.guard];simp [arg]
      have one : advanceReady.Runs (checked s) (checked m) (adaptiveCharge v bad+7) m.size :=
        (Routine.seq_runs 0 run (flag_runs m)).mono (by omega) (max_le le_rfl le_rfl)
      have room : m.size≤t.size := rest.input_size
      have entry := run.input_size
      obtain ⟨nil_,win_,fuel,live_,hot,paid⟩ := done_
      refine ⟨t,_,_,(Routine.while_step go one rest).mono (by omega) ?_,.more v call trace,
        nil_,win_,fuel,live_,(fun _ => hot (.inr trivial)),?_⟩
      · change max _ (max m.size t.size)≤_
        omega
      simp only [reports,List.map_cons,List.sum_cons] at paid ⊢
      omega
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
