module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorFire
import Mathlib.Tactic

/-! Route eight inputs from the saved sweep registers to the ray reader. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


namespace SweepEdges
open ColumnRay Fusion SymbolicApply
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

open Block
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {es : List Event} {ms : List (Ticket.Mark job τ)} {is : List ℕ}
local notation "emarks" => Ticket.Mark job τ


open ArchivePath (laneIds)
open Retiring (surviving)
open CrossingWire (restrictRows restrictRows_lookup)
open Indexing (retainedIds retained_simple ext_members)

variable {g' base : Heap} {x w : SiteData} {is₀ : List ℕ}
open Arc (dummy)


variable {bound : BoundRec} {l₀' r₀' : BoundRec} {middle : Heap}
  {gs : Heap} {east : Bool}

open ArchiveWindow Second CutList
open DisjointCoreBack DCH.Merger.Physical BridgeCode
open Start.Decode Refine
variable {u₁ u₂ : Loc} {v₀ : DisjointCoreTwoPhase.State}
  {k limit : ℕ}
local notation "newJob" => Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newData" => ScanData job.data b τ (floorHeap job) (edited job τ)
   (oldInner job τ) (job.x.family τ (!b))
local notation "static" => job.data.lane (!b)

open OracleArray
open SplitterFast (fastSplitter)

open CertRefine
variable {u₃ u₄ : Loc} {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {vs₀ : List Loc} {handle : Word} {phi : ℕ}

variable {ln rn : Line} {test : Exact.Query} {addr : Word}
  {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {c d' : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

open TieBookWrapper (Row)
variable {metal : TieBookWrapper.Row} {start finish : Word}
  {legalLeft legalRight : Bool}

namespace Anchor

open BackPrep (Source)
open MachineArc (Signals InputF takeBank)
abbrev Width := 52 + 2
abbrev Device := Width + Forward.Device
abbrev Pack := Fin Width → Word
abbrev Pair := Fin 2 → Word

def source : Fin Width ↪ Fin Device := Fin.castAddEmb _
def highSlots (i : Fin 8) : Fin 32 :=
  if i.val < 6 then ⟨i.val,by omega⟩ else if i = 6 then 12 else 15
def positions : Fin 8 ↪ Fin Forward.Device where
  toFun i := Forward.pin (high (highSlots i))
  inj' := by
    intro i j eq
    have h : highSlots i = highSlots j := by
      by_contra ne
      exact Exact.high_ne ne (Border.pins.injective eq)
    have inj : ∀ i j, highSlots i = highSlots j → i = j := by decide
    exact inj i j h
def destination := positions.trans (Banks.right Width Forward.Device)
theorem separate (i : Fin Width) (j : Fin 8) : source i ≠ destination j := by
  intro h
  have bad : i.val = Width + (positions j).val := congrArg Fin.val h
  omega
def input (east : Bool) (i : Fin 8) : Source Width :=
  let old (i : Fin 24) := Source.copy (Fin.castAdd 2 (takeBank east i))
  if i = 0 then old 6 else
  if i = 1 then old 7 else
  if i = 2 then .copy (Fin.natAdd 52 0) else
  if i = 3 then .copy (Fin.natAdd 52 1) else
  if i = 5 then old 8 else
  if i = 6 then old (if east then 11 else 12) else .nil

def program (sd east : Bool) : Routine Device 10 :=
  .seq (source 51) (Dock.fill source destination separate 51 (input east))
    (RegisterMap.program (fire sd east) (Banks.right Width Forward.Device))

def preload (inv : Signals) (pair : Pair) := (Banks.store inv pair ∅).reg

theorem distribute (east : Bool) (raw : Pack) (scratch : InputF) (g : Heap) (nil_ : raw 51 = .nil) :
    ∃ o : Forward.Memory, o.heap = g ∧
      (Dock.fill source destination separate 51 (input east)).Runs
        (Banks.store raw scratch g) (Banks.store raw o.reg o.heap) 20 g.keys.card ∧
      (∀ i, o.reg (positions i) = Dock.data (input east) raw i) := by
  let o := RegisterMap.store positions scratch ⟨Dock.data (input east) raw,g⟩
  let s := Banks.store raw scratch g
  have nil : s.reg (source 51) = .nil := (Banks.left_reg ..).trans nil_
  have same : s.reg ∘ source = raw := funext fun i => Banks.left_reg ..
  have call := Dock.fill_runs source destination separate 51 (input east) s nil
  rw [same] at call
  have value : RegisterMap.store destination s.reg ⟨Dock.data (input east) raw,s.heap⟩ =
      Banks.store raw o.reg o.heap := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (RegisterMap.outside _ _ _ (fun k => Ne.symm (separate j k))).trans
        ((Banks.left_reg ..).trans (Banks.left_reg ..).symm)
    rw [Fin.addCases_right]
    by_cases h : ∃ k, positions k = j
    · obtain ⟨k,rfl⟩ := h
      exact (RegisterMap.inside destination s.reg _ k).trans (RegisterMap.inside positions scratch _ k).symm
    have off (k) : positions k ≠ j := fun e => h ⟨_,e⟩
    have out (k) : destination k ≠ Fin.natAdd Width j := fun e =>
      off k ((Banks.right Width Forward.Device).injective e)
    exact (RegisterMap.outside _ _ _ out).trans
      ((Banks.right_reg ..).trans (RegisterMap.outside _ _ _ off).symm)
  rw [value] at call
  exact ⟨o,rfl,call.mono (by cases east <;> decide) le_rfl, fun i => RegisterMap.inside ..⟩
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
