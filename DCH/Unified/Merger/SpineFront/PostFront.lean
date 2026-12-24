module
public import DCH.Unified.Merger.SpineFront.PlainArchive
public import DCH.Unified.Merger.SpineFront.Sheltered
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract

def spineFrontRoutine (flip : Bool) : Routine ((140+R_win)+124) 10 :=
  .seq (arg 19) (readyRoutine flip) (blankBank.toRoutine (arg 19))

def workFront (flip : Bool) (xs : List Point) := readyTime flip xs + 1 + 16
def C_front := guardCost + 87 + stageTime
def C_front_space := 4

theorem front_budget (flip : Bool) (xs : List Point) :
    workFront flip xs ≤ C_front * (1 + xs.length) := by
  unfold workFront readyTime C_front
  have := guard_bound flip xs
  nlinarith

/-- The list links are on the locators. Cache ports above six may contain
incident and spine pointers, so the invariant only fixes the payload and backlink. -/
structure TableRows (g : Heap) (d : Bool) (lane : List Loc) (tag : Loc → Word → Prop) : Prop where
  unique : (lane.map Loc.addr).Nodup
  cells : ∀ i (hi : i < lane.length),
    let v := lane[i]
    let ids := lane.map Loc.addr
    v.side = d ∧ (v.base = none ↔ v.virtual = true) ∧
    (∃ row, g.lookup v.addr = some row ∧ row 0 = optPtr v.base ∧
      row 1 = DisjointCore.next ids i ∧ row 2 = .ptr v.cache ∧
      row 3 = DisjointCore.prev ids i ∧ row 4 = TieBookWrapper.bit d ∧
      row 5 = .ptr v.node ∧ tag v (row 7)) ∧
    ∃ row, g.lookup v.cache = some row ∧ (∀ j : Fin 10, j.val < 6 → row j = cacheRow v j) ∧
      row 6 = .ptr v.addr

def LaneMark (lane : List Loc) (v : Loc) (w : Word) :=
  w = optPtr v.shortcut ∨ w = .scalar 1 ∧ Sheltered lane v

abbrev LaneRows (g : Heap) (d : Bool) (lane : List Loc) :=
  TableRows g d lane (LaneMark lane)

abbrev FullLanes (g : Heap) (d : Bool) (lane : List Loc) :=
  TableRows g d lane (fun v w => w = optPtr v.shortcut)

theorem FullLanes.view {g : Heap} {d} {lane} (rows : FullLanes g d lane) : LaneRows g d lane := by
  refine ⟨rows.unique,fun i hi => ?_⟩
  obtain ⟨s,b,⟨_,rd,x₀,x₁,x₂,x₃,x₄,x₅,x₇⟩,cache⟩ := rows.cells i hi
  exact ⟨s,b,⟨_,rd,x₀,x₁,x₂,x₃,x₄,x₅,.inl x₇⟩,cache⟩

theorem LaneMark.visible {lane : List Loc} {v : Loc} {w : Word}
    (mark : LaneMark lane v w) (safe : ¬ Sheltered lane v) :
    w = optPtr v.shortcut := mark.resolve_right (fun m => safe m.2)

namespace LaneMark
variable {lane : List Loc} {v p : Loc} {w : Word}

theorem clear (mark : LaneMark lane v w) (ok : v.shortcut = none) :
    w = optPtr v.shortcut := by
  apply mark.visible
  rintro ⟨_,_,_,_,_,_,m,_⟩
  exact m ok

theorem left (mark : LaneMark lane v w) (nd : lane.Nodup)
    (edge : DisjointCoreCreate.Bridge.Consecutive lane p v) :
    w = optPtr v.shortcut ∨ w = .scalar 1 ∧ v.shortcut ≠ none ∧ p.shortcut = v.shortcut := by
  apply mark.imp_right
  rintro ⟨tag,safe⟩
  obtain ⟨a,b,eq⟩ := edge
  obtain ⟨mid,l,r,last,_,_,_,own,_⟩ :=
    safe.neighbors nd (left:=a ++ [p]) (right:=b) (by simp [eq])
  rw [List.getLast?_concat] at last
  exact ⟨tag,mid,(congrArg Loc.shortcut (Option.some.inj last)).trans own⟩

theorem right (mark : LaneMark lane v w) (nd : lane.Nodup)
    (edge : DisjointCoreCreate.Bridge.Consecutive lane v p) :
    w = optPtr v.shortcut ∨ w = .scalar 1 ∧ v.shortcut ≠ none ∧ p.shortcut = v.shortcut := by
  apply mark.imp_right
  rintro ⟨tag,safe⟩
  obtain ⟨a,b,eq⟩ := edge
  obtain ⟨mid,l,r,_,head,_,_,_,own⟩ := safe.neighbors nd eq
  exact ⟨tag,mid,(congrArg Loc.shortcut (Option.some.inj (show some p = some r from head))).trans own⟩

theorem from_left (mark : LaneMark lane v w) (nd : lane.Nodup)
    (edge : DisjointCoreCreate.Bridge.Consecutive lane p v) (ok : p.shortcut = none) :
    w = optPtr v.shortcut :=
  (mark.left nd edge).resolve_right (fun m => m.2.1 (m.2.2.symm.trans ok))

theorem from_right (mark : LaneMark lane v w) (nd : lane.Nodup)
    (edge : DisjointCoreCreate.Bridge.Consecutive lane v p) (ok : p.shortcut = none) :
    w = optPtr v.shortcut :=
  (mark.right nd edge).resolve_right (fun m => m.2.1 (m.2.2.symm.trans ok))

end LaneMark

/-- The queue is owned separately. The physical exterior has the new lanes,
surviving cuts and both pruned archives. The historical geometry still refers
to the old columns, including the two splice positions saved for reconstruction. -/
structure PostFront (root : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem)
    (owned ext : Heap) (x data : Data) (a : Anchors) (lo hi : Loc)
    (rows : List (Bool × SiteData)) (l r : List ℕ) (vs : List Loc) : Prop where
  input : Split s.heap h f
  slab : ∃ m before,
    PostSlab root I J K G u b flip p xs h f (low m) owned before x a lo hi rows l r
  split : Split t.heap owned (ext ∪ f)
  disjoint : ext.Disjoint f
  footprint : Footprint root x lo hi a b flip xs h f owned ext
  keys : owned.keys = ((rows.map Prod.snd).flatMap SiteData.ids).toFinset
  interval : addresses x = l ++ (ids rows ++ r)
  contiguous : ∃ pre post, SpineCore.spine x = pre ++ (rows.map Prod.snd ++ post)
  small : 1 ≤ rows.length ∧ rows.length ≤ 24
  clean : NoStale x (ids rows) a.pivot
  saved : Saved (low (core (frontBase t))) h root l (ids rows) r
  head : t.reg (arg 1) = front (ids rows)
  queue : WindowQueue.Rows t.heap (rows.map Prod.snd)
  closed : ∀ z ∈ rows.map Prod.snd, ClosedSite x t.heap z
  reverse : ∀ z, (true,z) ∈ rows → z.inner = []
  model : Forecast x data I J K G b flip a lo hi xs vs
  expiry : ∀ᶠ τ in levels, obsolete x b a lo hi flip xs =
    expired x τ b ((painted τ J G).side b).toFinset
  pins : SurvivingCutPins data ext
  patch : Nonempty (PhysMergerStep.PatchRows (data.lane b) lo hi flip b xs)
  names : ∀ q ∈ I.visible, q ≠ p → u' q = u q ∧ u' q ∈ ext
  tagged : ∀ d, Tagged ext (data.lane d) (data.jump d)
  live : ∀ d, ∀ v ∈ data.lane d, ViewLive ext v (MaskedAt x h v)
  lanes : ∀ d, LaneRows ext d (data.lane d)
  targets : ∀ d, ∀ v ∈ data.lane d, ∀ i ∈ v.shortcut, ∃ k ∈ data.cuts d, k.addr = i
  nodes : ∀ d, ∀ v ∈ data.lane d, ∃ row, ext.lookup v.addr = some row ∧
    row 0 = optPtr v.base ∧ row 4 = TieBookWrapper.bit d ∧ row 5 = .ptr v.node
  archive : data.archive = outerSites x lo a.pivot hi (ids rows)
  plain : data.both.filter (fun z => z.owner.isNone) = ext_plain x rows
  residents : ∀ d, ∀ z ∈ data.archive d, ClosedSite x ext z
  chains : ExteriorArchives data ext root
  spine : line ext (l ++ r)
  owners : OwnerRows x h ext lo a.pivot hi
  cache : ∀ v ∈ x.all, v ≠ a.pivot → ext.lookup v.cache = h.lookup v.cache
  links : ∀ᶠ τ in levels, ∃ c, SpineCore.Geometry τ (painted τ I K) x h c ∧
    OuterPins τ (painted τ I K) x ext c a.pivot ∧
    OuterOwners τ (painted τ I K) x ext c lo a.pivot hi
  released : ∀ z ∈ x.both, ∀ o ∈ z.owner, o ∈ damageOwners x lo a.pivot hi →
    ∀ i ∈ z.ids, i ∉ t.heap
  indices : ∃ base old tab ws,
    ViewGraph x root base old tab ∧ SpineOverlay x old h ∧ Snapshot x lo a.pivot hi root ws ∧
    ∀ v ∈ x.all, active a.pivot flip v →
      (∃ u : IncidentRec, u.addr = (tab v).addr ∧ ext.lookup u.addr = some (incidentRow u)) ∧
      Cleared x lo a.pivot hi (ids rows) ext (tab v).addr ∧
      (∀ j, damageMask x a.pivot flip tab ws (tab v).addr j →
        ∀ row, ext.lookup (tab v).addr = some row → row j = .nil)
  search : FrontSearch t data ext
  blank : EmptyBank t
  credit : workFront flip xs + archiveReserve (ext_plain x rows) +
    archiveReserve (rows.map Prod.snd) ≤ x.reserve + C_front * (1 + xs.length)

end DCH.Unified.Merger.SpineFront
