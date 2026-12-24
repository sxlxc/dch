module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPending
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDrop
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPair
import Mathlib.Tactic

/-! Join two arcs and reclaim all four obsolete end records. -/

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



def jointPulse (image : SourceMap M) (b : Bool) :=
  Routine.seq (Banks.right M Device (rawPin 51)) (pulse image b true true)
    (RegisterMap.program dropJoint (rawPin.trans (Banks.right M Device)))

private theorem raw_after {o : Store Device 10} {rows : List SiteData}
    (ok : Performed job τ true true inv g x w p₁ p₂ u₁ u₂ start finish o rows k) (i : Fin 52) :
    o.reg (rawPin i) = inv i := by
  obtain ⟨t,_,_,_,doc,_,same,_⟩ := ok.proof
  obtain ⟨st,r,v,eq,_,_⟩ := doc.result
  refine (same (Fin.castAdd R_tp i)).trans ?_
  rw [eq]
  exact (Banks.left_reg ..).trans (Banks.left_reg ..)

private theorem detach {U : ℕ} {r : Fin U → Word}
    (pin : Fin 52 ↪ Fin U) (eq : ∀ i, r (pin i) = inv i)
    (step : dropJoint.Runs ⟨inv,g⟩ ⟨inv,base⟩ 7 g.keys.card) :
    (RegisterMap.program dropJoint pin).Runs ⟨r,g⟩ ⟨r,base⟩ 7 g.keys.card := by
  have a (h : Heap) : RegisterMap.store pin r ⟨inv,h⟩ = (⟨r,h⟩ : Store U 10) := by
    have b : RegisterMap.gather pin (⟨r,h⟩ : Store U 10) = ⟨inv,h⟩ := by
      exact congrArg (fun a => (⟨a,h⟩ : Store 52 10)) (funext eq)
    rw [←b]
    exact RegisterMap.store_gather pin (⟨r,h⟩ : Store U 10)
  have go := RegisterMap.runs _ pin r step
  rw [a,a] at go
  exact go

variable {q}

private theorem joint_swap {o : Store Device 10} {rows : List SiteData}
    (active : Pending q g [x,w]) (input : Input job [x,w]) (pr : Preconditions job τ)
    (ok : Performed job τ true true inv g x w p₁ p₂ u₁ u₂ start finish o rows k) :
    ∃ g', Region o.heap g' (desc x.hi ++ desc w.lo) ∧
      Swap g g' (claim [x,w]) (rows.flatMap SiteData.ids) ∧ Stored g' rows := by
  obtain ⟨_,_,_,_,_,new,_,_⟩ := ok.proof
  have ordered : (claim [x,w]).Perm (allocation x w ++ (desc x.hi ++ desc w.lo)) := by
    simpa [claim] using joint_perm x w
  have n : (claim [x,w]).Nodup := by
    have one := (List.nodup_append.mp
      (simple_ids pr.actual pr.edit (input.member (by simp : x ∈ [x,w])))).2.1
    have two := (List.nodup_append.mp
      (simple_ids pr.actual pr.edit (input.member (by simp : w ∈ [x,w])))).2.1
    have off := Input.off (old:=[x]) (other:=[w]) input pr
    simp only [claim,List.flatMap_cons,List.flatMap_nil,List.append_nil] at off ⊢
    exact List.nodup_append.mpr ⟨one,two,fun _ a _ b eq => off a (eq.symm ▸ b)⟩
  obtain ⟨base,old⟩ := isolate n (active.live pr input)
  have cut := (new.swap.back (old.perm ordered)).move
  obtain ⟨g',reg,rest⟩ := cut.partition
  have a : Book g' [] rows rows := new.ready.book.move (by
    intro i mi
    have live := (rest.domain i).mpr (Or.inl mi)
    exact Refine.projected reg i live)
  exact ⟨g',reg,⟨base,old,rest⟩,a.sites,a.edit,a.spine⟩

theorem joint_runs {image : SourceMap M} {r : Fin M → Word} {other : SiteData}
    (at_ : r ∘ image = inv) (src : SourceArgs job inv tag)
    (active : Pending q g [x,w]) (stock : Input job [x,w]) (pre : Preconditions job τ)
    (left : held inv false x guard ln) (right : held inv true w other rn)
    (hi : x.hi.line = some ln) (lo : w.lo.line = some rn)
    (last : g.lookup job.hi.addr = some metal)
    (input : PreparedArc job τ true true g x w vs₀ p₁ p₂ ln.a rn.b (.ptr job.lo.addr) (metal 3))
    (search : Bool → Update.Query) (free : Fin Device → Word) :
    ∃ o rows k g', (jointPulse image b).Runs (Banks.store r free g) (Banks.store r o.reg g')
      (loading image + k + 8) (g.keys.card + allowance I xs) ∧
      Performed job τ true true inv g x w p₁ p₂ ln.a rn.b (.ptr job.lo.addr) (metal 3) o rows k ∧
      Swap g g' (claim [x,w]) (rows.flatMap SiteData.ids) ∧ Stored g' rows := by
  obtain ⟨o,rows,k,go,ok⟩ := pulse_runs at_ src input
    (run_pair pre src left right last input (Space.local_room input g) search) free
  obtain ⟨g',cut,swap,done⟩ := joint_swap active stock pre ok
  let pin := rawPin.trans (Banks.right M Device)
  have eq (i : Fin 52) : (Banks.store r o.reg o.heap).reg (pin i) = inv i :=
    (Banks.right_reg r o.reg o.heap (rawPin i)).trans (raw_after ok i)
  have drop := detach pin eq (dropJoint_runs left right hi lo cut)
  have fit : o.heap.keys.card ≤ g.keys.card + allowance I xs := go.output_size
  exact ⟨o,rows,k,g',(Routine.seq_runs _ go drop).mono le_rfl (max_le le_rfl fit),ok,swap,done⟩

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
