module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMount
import Mathlib.Tactic

/-! Load the arc signals without disturbing the caller's table. -/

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

namespace MachineArc
variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

variable {tag : Word} {pad : Fin R_tp → Word} {blank : Fin Width → Word}

variable {after : Store Device 10}

open WingChain
variable {M : ℕ}
abbrev SourceMap (M : ℕ) := Fin 52 → Fin M

def rawPin : Fin 52 ↪ Fin Device := (Fin.castAddEmb R_tp).trans (Fin.castAddEmb Width)

def pull (image : SourceMap M) : Fin 52 → Source M := Source.copy ∘ image

def pulse (image : SourceMap M) (b l r : Bool) :=
  Mount.filled rawPin (image 51) (pull image) (code b l r)

def loading (image : SourceMap M) := Dock.cost (image 51) (pull image) + 1

theorem load_pulse {image : SourceMap M} {r : Fin M → Word}
    (at_ : r ∘ image = inv) (free : Fin Device → Word) :
    ∃ pad blank, Mount.values rawPin (pull image) r free = (board inv pad blank g).reg := by
  let v := Mount.values rawPin (pull image) r free
  let s : Store Device 10 := ⟨v,g⟩
  let t := s.base (R:=CopyWidth) (K:=Width)
  have correct : (t.base (R:=52) (K:=R_tp)).reg = inv := by
    funext i
    exact (Mount.values_get rawPin (pull image) r free i).trans (congrFun at_ i)
  refine ⟨t.extra (R:=52) (K:=R_tp),s.extra (R:=CopyWidth) (K:=Width),?_⟩
  rw [←correct]
  have a : Banks.store (t.base (R:=52) (K:=R_tp)).reg (t.extra (R:=52) (K:=R_tp)) g = t :=
    Store.extend_base _
  rw [board,a]
  exact (congrArg Store.reg (Store.extend_base s)).symm

theorem pulse_runs {image : SourceMap M} {r : Fin M → Word}
    (at_ : r ∘ image = inv) (src : SourceArgs job inv tag)
    (input : PreparedArc job τ legalLeft legalRight g' x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (call : ∀ pad blank, ∃ t ys n, (routine b legalLeft legalRight).Runs (board inv pad blank g)
        t (overhead legalLeft legalRight + n) (g.keys.card + openRoom*(volume I + xs.length)) ∧
      Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish t ys n)
    (free : Fin Device → Word) :
    ∃ o ys cost, (pulse image b legalLeft legalRight).Runs (Banks.store r free g)
        (Banks.store r o.reg o.heap) (loading image + cost) (g.keys.card + allowance I xs) ∧
      Performed job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish o ys cost := by
  obtain ⟨pad,blank,eq⟩ := load_pulse (g:=g) at_ free
  obtain ⟨o,ys,k,run,ok⟩ := wrapped input (call pad blank)
  have nil_ : r (image 51) = .nil := (congrFun at_ 51).trans src.nil
  have go := Mount.filled_runs (blank:=free) rawPin (image 51) (pull image) (code b legalLeft legalRight)
    (h:=g) nil_ (t:=o) (cost:=k) (peak:=g.keys.card + allowance I xs) (by rw [eq];exact run)
  exact ⟨o,ys,k,go.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),ok⟩

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
