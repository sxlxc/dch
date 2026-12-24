module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSelect
public import DCH.Unified.Merger.DisjointCore.ViewGraph
public import DCH.Unified.Merger.SpineFront.Sheltered
import Mathlib.Tactic

/-! At a crossing, neither endpoint of the opposite edge can be buried inside a shortcut. -/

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


open TwoPhaseEngine.Cursor
variable {data : Data} {sd : Bool} {v₁ v₂ : Loc} {e₀ : EdgeEquality S T H}
  {g₀ : Heap} {bs : List Loc}

theorem pair (line : ChainAt bs τ T)
    (ma : v₁ ∈ bs) (mb : v₂ ∈ bs)
    (adj : Adjacent (upperVertices T) (v₁.eval τ) (v₂.eval τ)) :
    ∃ pre post, bs = pre ++ v₁ :: v₂ :: post := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · exact (lt_irrefl _ adj.2.2.1).elim
    exact (adj.2.2.1.asymm (line.lt hj hi gt)).elim
  have eq : j = i+1 := by
    by_contra ne
    have next := line.edge (i:=i) (by omega)
    exact (line.lt (i:=i+1) (by omega) hj (by omega)).not_ge
      (adj.2.2.2 _ next.2.1 next.2.2.1)
  subst j
  exact ⟨bs.take i,bs.drop (i+2),by
    rw [←List.drop_eq_getElem_cons hj,←List.drop_eq_getElem_cons hi,List.take_append_drop]⟩

theorem strictly_above {k : Shortcut} {u v z : Point}
    (l : k.height u.1 < u.2) (r : k.height v.1 < v.2)
    (seg : z ∈ _root_.segment ℝ u v) : k.height z.1 < z.2 := by
  obtain ⟨s,t,a,b,one,rfl⟩ := seg
  change k.height (s*u.1+t*v.1) < s*u.2+t*v.2
  have lin : k.height (s*u.1+t*v.1) = s*k.height u.1 + t*k.height v.1 := by
    unfold Shortcut.height
    rw [show t = 1-s by linarith]
    ring
  rw [lin]
  rcases a.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le a) (mul_lt_mul_of_pos_left r (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l h) (mul_le_mul_of_nonneg_left r.le b)

theorem uncovered (physical : Physical data g₀ sd) (geom : TwoPhaseEngine.Cursor.Model data sd τ T H)
    (ma : v₁ ∈ data.lane sd) (mb : v₂ ∈ data.lane sd)
    (seg : e₀.point ∈ _root_.segment ℝ (v₁.eval τ) (v₂.eval τ))
    (non : v₁.shortcut ≠ none) (same : v₁.shortcut = v₂.shortcut) : False := by
  obtain ⟨i,m⟩ := Option.ne_none_iff_exists'.mp non
  obtain ⟨c,mc,rfl⟩ := physical.owner _ ma _ m
  obtain ⟨k,ek,l⟩ := (geom.owned _ ma _ mc).mp m
  obtain ⟨k',ek',r⟩ := (geom.owned _ mb _ mc).mp (same.symm.trans m)
  cases Option.some.inj (ek.symm.trans ek')
  have hit : k ∈ data.family τ sd := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ek⟩)
  have sub : clippedRegion (upperClosure T) H ⊆ k.halfplane := by
    rw [←geom.region]
    intro p hp
    exact mem_iInter₂.mp hp.2 k hit
  have no := closure_minimal sub k.halfplane_closed e₀.facing.1
  exact (strictly_above l r seg).not_ge no

theorem readable (physical : Physical data g₀ sd) (geom : TwoPhaseEngine.Cursor.Model data sd τ T H)
    (ma : v₁ ∈ data.lane sd) (mb : v₂ ∈ data.lane sd)
    (adj : Adjacent (upperVertices T) (v₁.eval τ) (v₂.eval τ))
    (seg : e₀.point ∈ _root_.segment ℝ (v₁.eval τ) (v₂.eval τ)) :
    ¬scalarTag g₀ v₁.addr ∧ ¬scalarTag g₀ v₂.addr := by
  obtain ⟨us,vs,eq⟩ := pair geom.chain ma mb adj
  have nd : (data.lane sd).Nodup := List.Nodup.of_map Loc.addr physical.rows.unique
  constructor
  · apply physical.readable ma
    rintro ⟨pre,w,z,tail,eq',_,non,_,_,same⟩
    have step : data.lane sd = (pre ++ [w]) ++ v₁::z::tail := by simpa using eq'
    have pos := (SpineFront.lane_cut nd eq step).2
    cases (List.cons.inj pos).1
    exact uncovered physical geom ma mb seg non same.symm
  apply physical.readable mb
  rintro ⟨pre,w,z,tail,eq',_,non,_,same,_⟩
  have step : data.lane sd = (pre ++ [w]) ++ v₂::z::tail := by simpa using eq'
  have now : data.lane sd = (us ++ [v₁]) ++ v₂::vs := by simpa using eq
  have pos := (SpineFront.lane_cut nd now step).1
  have same' : v₁ = w := Option.some.inj (by simpa using congrArg List.getLast? pos)
  subst w
  exact uncovered physical geom ma mb seg (same.symm ▸ non) same

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
