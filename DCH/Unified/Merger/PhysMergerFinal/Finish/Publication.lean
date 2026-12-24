module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MountedRoute
public import DCH.Unified.Merger.PhysMergerFinal.CoreClosure
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommitRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinProof
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePath
import Mathlib.Tactic

/-! The publishing pass needs its own join result and corresponding rows.
The splitter credit witness is allowed to differ from the interpretation
chosen by the edit prefix. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open GuardWindow.Queue (Ticket)
open SpineCore.Init
open MergerCharges
open TieBookWrapper (Mem)
set_option maxRecDepth 4096

/-- The ordinary ledger and the indexed traversals can use different
potential functions. This interface charges one concrete join and retains
its peak bound independently of the proof used to settle its work. -/
def Redeemed (P : Invariant) (I J : Inputs) (G : Finset Point) (q : Point)
    (L : List Point) (k front phase : ℕ) (p : Plan) (run : Join p)
    (w : SpineBack.Window) (y : Data) (scale : ℕ) :=
  (P.pricing = ordinary ∧ Selective.work w + 1 ≤ localRate scale * (units I J L + w.sites.mid.length) ∧ ∃ old, charge I old ≤ k ∧
    Nonempty (SpineFees I J L old y front phase (p.units run.qs run.rs) scale)) ∨
  (p.left.space + p.right.space ≤ 6*C_back*(volume I + L.length) ∧
    front+phase+prep p+(p.work run.rs (delivered I J q).length+1+Selective.work w)+P.pricing.balance J G y ≤
      k+(C_back+P.pricing.rate)*units I J L)

/-- Use the actual state produced by the join. The first two links of
the archive may change during that pass. Only links 7 and 8 carry the spine. -/
structure Publication (P : Invariant) (d : Directory) (k front phase : ℕ)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (u' : Name) (p : Plan) (w : SpineBack.Window) where
  run : Join p
  committed : Heap
  left : w.left = job.l
  right : w.right = job.right
  inner : Extract.line p.frame w.fresh
  stored : w.fresh ⊆ (p.west.fresh ++ p.east.fresh).map SiteData.addr
  rootAt : p.hull.root = root
  events : ∀ᶠ t in levels, ScheduleAt p.events t (painted t I K) (painted t J G)
  core : Heap
  tracks : Tracks p.x (installed p.jumps p.jobs) core
  tape : ∃ g, Split committed core g ∧ Hull.Boxes f g p.jobs
  y : Data
  base : Heap
  placed : Heap
  tab : IncidentTable
  repair : Mounted d I J K G q u u' p y base
  placement : Placement base placed y.all.toFinset tab
  slots : ∀ v ∈ y.all, OwnerSlots y v (tab v)
  index : Origins.Exact y tab
  hits : HitIndex y tab
  full : HitBalance.Complete y tab
  setup : Repair.Prepared y tab w J G root placed
    (p.hull.heap (values d J G u') (delivered I J q) core)
  start : Selective.Starts y w J G
  local_ : Selective.Local y w J G
  scale : ℕ
  locality : Locality y w I J G L p scale
  fees : Redeemed P I J G q L k front phase p run w y scale
  renewal : ((∀ᶠ t in levels,
    DisjointCoreBack.Renewal p job.x y (painted t I K) (painted t J G) t) ∧
    Tests job.x y I J K G) ∨ KeptGeometry y J G
  extra : P.holds y J G
  pack : MaskData job y setup.masks

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}
variable (a : Publication P d k front phase job u' p w)

theorem nextDir (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset)) : DirStored10 d f J.points := by
  refine TieBookWrapper.growDir dir ?_ (fun _ _ => id)
  cases edit with
  | flip => exact Finset.subset_union_left
  | replace legal _ edit gone => exact TieBookWrapper.afterSub legal edit gone

namespace Publication
include a

theorem hand : Handoff w (saved job) root job.ext p.frame :=
  handoff (p:=p) a.left a.right a.inner

theorem readyAt (edit : PerturbedEdit I K side q L J G flip) :
    IndexedHull.Input flip p.x (installed p.jumps p.jobs) p.hull p.jobs (values d J G u') (delivered I J q) a.committed a.core f := by
  obtain ⟨ready,one⟩ := a.repair.ready edit
  have graph := a.repair.graph
  rw [a.rootAt] at graph
  have logic := a.repair.logical_of_renewal a.run.joined edit (before job).logical.cert
    (a.renewal.imp_left And.left) a.hits a.full
  have path := IndexedHull.prepared_path graph a.placement logic.bare a.slots
    a.repair.contour a.repair.index.retained.nodes a.setup a.tracks
  have low := readLow a.setup.incoming.normalized.toMask
  have first := placedLow a.repair.graph a.placement
  have back := unsew p.hull (values d J G u') (delivered I J q) a.core
  exact ⟨path,a.tracks,a.tape,
    back.ready (a.setup.frame.low.ready (low.ready (first.ready ready))),one⟩

theorem slabs (edit : PerturbedEdit I K side q L J G flip) :
    p.left.space + p.right.space ≤ 6*C_back*(volume I+L.length) := by
  rcases a.fees with ⟨_,_,_,_,⟨fees⟩⟩ | other
  case inr => exact other.1
  obtain ⟨_,e⟩ := ordinaryEdit edit
  subst J
  have count := charges_space fees.left.charges fees.right.charges
  have report := report_space (I:=I) (side:=side) (p:=q) (L:=L)
  obtain ⟨one,two⟩ := rateCaps fees
  have costs := fees.cover.trans (Nat.add_le_add (Nat.mul_le_mul_right _ one)
    (Nat.mul_le_mul_right _ two))
  rw [←Nat.mul_add] at costs
  have cap := costs.trans (Nat.mul_le_mul_left C_back
    (show units I (I.replace side q L) L + (fees.A.card+fees.B.card) ≤
      3*(volume I+L.length) by unfold units volume;omega))
  rw [Nat.mul_left_comm] at cap
  rw [Nat.mul_assoc]
  unfold Plan.units renewalSize at cap
  unfold Slab.Plan.space
  omega

end Publication

end DCH.Unified.Merger.PhysMergerFinal.Finish
