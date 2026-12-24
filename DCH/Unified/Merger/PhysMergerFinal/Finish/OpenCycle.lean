module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSideMerge
import Mathlib.Tactic

/-! Combine the inner arc execution with the matching selected anchor and splice the two results. -/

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

open MachineArc (Signals Inputs124 InputF CopyRegs SourceMap Device Width)
open WingChain
namespace SideRun
variable {M : ℕ} {image : SourceMap M} {reg : Fin M → Word}

variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

variable {tag : Word} {pad : Fin R_tp → Word} {blank : Fin MachineArc.Width → Word}

variable {after : Store Device 10}

variable {anchor : SiteData} {o : Store Anchor.Device 10} {zs : List SiteData}
  {oldRows : List SiteData} {pair : Fin 2 → Word} {p₃ p₄ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {inbox : Pad (Loaded M)} {sideHeap : Heap}

variable {outside : Pad Device} {fire : Routine (Wait M) 10} {extra : ℕ}

def board (r : Pad M) (a : Pad Device) (b : Pad Anchor.Device) (d : Pad 16) (g : Heap) :=
  ((Banks.store r a g).extend b).extend d

def price (a b : ℕ) := a + b + 265

theorem cycle_runs
    (active : WingChain.Pending q g (oldRows ++ [anchor])) (stock : WingChain.Input job (oldRows ++ [anchor]))
    (pre : Preconditions job τ) (sg : Anchor.Signs job τ)
    (at_ : reg ∘ image = inv) (src : MachineArc.SourceArgs job inv addr)
    (hold : MachineArc.held inv east arc anchor line)
    (bound : extra ≤ 8)
    (called : fire.Runs (Banks.store reg outside g) (Banks.store reg after.reg sideHeap)
      (MachineArc.loading image + time + extra) (g.keys.card + MachineArc.allowance I xs))
    (doc : MachineArc.Performed job τ legalLeft legalRight inv g x w
      p₁ p₂ u₁ u₂ start finish after ys time)
    (left : BlockRows g sideHeap (claim oldRows) [] ys ys)
    (input : MachineArc.Scope q sideHeap anchor →
      Anchor.Prepared job τ sideHeap anchor east (Anchor.takeStart east line) c p₃ p₄ u₁ u₂)
    (search : Bool → Update.Query) (blank : Pad Anchor.Device) (free : Pad 16) :
    ∃ v z t k, (cycle image b east legalLeft legalRight fire).Runs
        (board reg outside blank free g) v (price time k)
        (g.keys.card + 2*MachineArc.allowance I xs) ∧
      Anchor.Performed job τ sideHeap anchor p₃ p₄ t z k ∧
      v.reg ∘ prior M = reg ∧
      v.reg ∘ Fin.castAdd 16 ∘ onArc M = after.reg ∧
      (outPorts M).Reads v.reg (pull east ys z) (pull east ys z) ∧

      BlockRows g v.heap (claim (oldRows ++ [anchor])) [] (pull east ys z) (pull east ys z) := by
  have ctx := active.follow pre stock left.swap anchor List.mem_cons_self
  let side := Banks.store reg after.reg sideHeap
  have reader : side.reg ∘ copy image = inv := by
    funext i
    exact (Banks.left_reg ..).trans (congrFun at_ i)
  have ends : side.reg ∘ index M legalLeft legalRight =
      Anchor.reused legalLeft legalRight after := by
    funext i
    exact Banks.right_reg ..
  obtain ⟨west,right⟩ := Anchor.reuse_done doc
  obtain ⟨t,z,k,run,new⟩ := Anchor.pulse_runs reader ends pre sg (input ctx) src hold
    west right search blank
  let r := (Banks.store side.reg t.reg t.heap).reg
  have init : r ∘ old M = reg := by
    funext i
    exact (Banks.left_reg ..).trans (Banks.left_reg ..)
  have record : r ∘ onArc M = after.reg := by
    funext i
    exact (Banks.left_reg ..).trans (Banks.right_reg ..)
  have zero : r (old M (image 51)) = .nil :=
    (congrFun init _).trans ((congrFun at_ 51).trans src.nil)
  have next : BlockRows sideHeap t.heap (claim [anchor]) [] z z := by
    obtain ⟨_,_,_,_,_,piece,_⟩ := new.proof
    refine ⟨?_,piece.ready.book⟩
    rw [show claim [anchor] = pairIds anchor by simp [claim]]
    exact piece.swap
  have off := stock.off pre
  have live := (active.restrict (List.subset_append_right oldRows [anchor])).live pre stock.split.2
  obtain ⟨v,stitch,same,ports,rows⟩ := output off live left next
    (inbox:=r) ((arc_read doc).pull record)
    ((guard_read new).pull (funext fun _ => Banks.right_reg ..)) zero east free
  have both := Routine.seq_runs (old M (image 51)) (fire.bank_runs blank called) run
  have all := Routine.seq_runs (prior M (image 51))
    (Routine.bank_runs _ free both) stitch

  refine ⟨v,z,t,k,all.mono ?_ ?_,new,funext fun i => (congrFun same _).trans (congrFun init i),
    funext fun i => (congrFun same _).trans (congrFun record i),ports,rows⟩
  · rw [arc_cost,guard_cost,price]
    omega
  have a : sideHeap.keys.card ≤ g.keys.card + MachineArc.allowance I xs := called.output_size
  have b : t.size ≤ sideHeap.keys.card + MachineArc.allowance I xs := run.output_size
  change t.heap.keys.card ≤ _ at b
  omega

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
