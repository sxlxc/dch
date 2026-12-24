module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorProbe
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorStock
import Mathlib.Tactic

/-! The single changed line now records the correct exit. All other rows of the cell remain intact. -/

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

variable {anchor : SiteData} {v next : Loc} {line : Line}
open DisjointCoreTwoPhase (saved)
local notation "faceD" => DisjointCoreFront.boundary anchor (!east)
local notation "holdD" => DisjointCoreFront.boundary anchor east

variable {s₀ s₁ : DisjointCoreTwoPhase.State}

structure Oriented (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (g base : Heap) (anchor : SiteData) (w : BoundRec)
    (c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (east : Bool) : Prop where
  share : w.addr = (DisjointCoreFront.boundary anchor (!east)).addr
  line : (w.line.map Line.addr).toList =
    ((DisjointCoreFront.boundary anchor (!east)).line.map Line.addr).toList
  matches_ : w.matches τ (!east) (.selected c)
  left : Legible job g (DisjointCoreFront.boundary anchor east)
  right : Legible job g w
  region : Region g base (pairIds anchor)
  storage : Contains anchor.storage g

theorem reset_legible (old : Stocked job g anchor east)
    (aim : Aim job τ east anchor line next c)
    (out : Reset job τ east anchor line next c g s₀)
    (reg : Region g base (pairIds anchor)) :
    ∃ w, Oriented job τ s₀.heap base anchor w c east := by
  obtain ⟨a,y,rt,result,contact,ray⟩ := out.result
  let j := shot b (!east) anchor line next
  let l := completed east anchor line next a y rt
  let w := Scan.installHit faceD j.line a y rt
  have wl : w.line = some l := rfl
  have rt_ : l.addr = line.addr := rfl
  have rw_ : s₀.heap = g.insert line.addr (lineRow l) := result
  have rd : s₀.heap.lookup l.addr = some (lineRow l) := by rw [rw_,rt_];exact Finmap.lookup_insert _
  have ml : line.addr ∈ desc faceD := by simp [desc,aim.link]
  have key := desc_mem (!east) ml
  have captured := aim.probe.setup
  have geom : Scan.Geometry τ anchor (!east) j.line a y c :=
    ⟨captured.edge,by cases east <;> exact captured.vertex,captured.origin,contact⟩
  refine ⟨w,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [wl,aim.link];rfl
  · cases east <;> exact geom.matches (rt:=rt)
  · apply old.kept.move
    intro i m r read
    rw [rw_,Finmap.lookup_insert_of_ne _ (desc_off reg.unique east _ m _ ml),read]

  · have row : boundRow w = boundRow faceD := by
      simp [boundRow,w,Scan.installHit,aim.link,aim.kind,j,shot,rayLine,Scan.record]
    have ends : Refine.Ends (floorHeap job) l := aim.probe.ends
    obtain ⟨first,last⟩ := ray_live (floor_pinned job _) ray
    have named : Refine.EndAt job.data b w := by
      refine .inr ⟨rfl,⟨aim.source,?_⟩,?_⟩
      · intro z hz
        cases Option.some.inj (wl.symm.trans hz)
        cases east
        · exact ⟨aim.source,aim.neighbor⟩
        exact ⟨aim.neighbor,aim.source⟩
      intro z hz
      cases Option.some.inj (wl.symm.trans hz)
      exact ⟨a,rfl,ray⟩
    refine ⟨?_,named,?_,?_,?_,?_⟩
    · have diff : (faceD).addr ≠ line.addr := by
        cases east <;> exact aim.probe.setup.other
      change s₀.heap.lookup (faceD).addr = _
      rw [rw_,Finmap.lookup_insert_of_ne _ diff,row,old.front.2.1]
    · intro z hz
      cases Option.some.inj (wl.symm.trans hz)
      exact rd
    · intro _ z hz
      cases Option.some.inj (wl.symm.trans hz)
      refine ⟨cache_tag ends.1,cache_tag ends.2,?_,fun v mv => (last v mv).1⟩
      intro v mv
      cases Option.some.inj (show some a = some v from mv)
      exact first
    · intro z hz
      have eq : facingLine w = some l := rfl
      cases Option.some.inj (eq.symm.trans hz)
      exact ends
    intro _ z hz v mv u mu
    cases Option.some.inj (wl.symm.trans hz)
    cases Option.some.inj (show some a = some v from mv)
    exact (last u mu).2
  · refine ⟨reg.unique,reg.free,?_,?_⟩
    · intro i
      rw [rw_,Finmap.mem_insert,reg.domain]
      exact or_iff_right_of_imp (fun eq => .inl (eq.symm ▸ key))
    intro i r read
    rw [rw_,Finmap.lookup_insert_of_ne _ (fun eq : i = line.addr => reg.free i (eq.symm ▸ key)
      (Finmap.mem_of_lookup_eq_some read)),reg.keep _ _ read]
  intro i r read
  have d := (List.nodup_append.mp reg.unique).2.2
  have m : line.addr ∈ Border.heads anchor.lo anchor.hi := by
    apply (heads_perm ..).mem_iff.mpr
    cases east <;> [exact List.mem_append_right _ ml;exact List.mem_append_left _ ml]
  have off : i ≠ line.addr :=
    Ne.symm (d _ m _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))
  rw [rw_,Finmap.lookup_insert_of_ne _ off,old.payload _ _ read]
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
