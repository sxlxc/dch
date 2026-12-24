module
public import DCH.Unified.Merger.PhysMergerStep.Handoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

open DCH.JoinDelete.Physical (Directory)

def ScanHistory (x data : Data) (I J : Inputs) (K G : Finset Point) (p : Point) (a : Anchors)
    (lo hi : Loc) (b flip : Bool) (xs : List Point)
    (patch : PatchRows (data.lane b) lo hi flip b xs) (τ : Params) :=
  ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
    view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
    patch.rows.map (Loc.eval τ) = view.patch ∧
    ∃ w : History.GuardAt τ I J K G b x a lo hi view,
      Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
        ((painted τ J G).side b).toFinset) ∧
      BandSources τ x data b J G view w.faces.part.live.bands ∧
      ∀ mid : Opposite (K:=x.family τ (!b))
        (storedRows (UpperChain ((painted τ I K).side b).toFinset) rfl)
        w.faces.part.live.bands, mid.selections = ∅

theorem scan_history (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (edit : PerturbedEdit I K b p xs J G flip)
    (patch : PatchRows (data.lane b) lo hi flip b xs) :
    ∀ᶠ τ in levels, ScanHistory x data I J K G p a lo hi b flip xs patch τ := by
  obtain ⟨d,lanes,_,_,_,wait,_⟩ := out.handoff
  filter_upwards [out.geometry,edit.geometry,wait.chains] with τ hist call chains
  obtain ⟨same,view,old,fresh,w,fr,_⟩ := hist
  have visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point) := by
    rw [←same,old]
    cases b
    · rw [Finset.union_comm];exact mem_upperChain.mp call.1.edit.exposed
    exact mem_upperChain.mp call.1.edit.exposed
  refine ⟨view,old,fresh,patch.eval w.facts.west w.facts.east fresh,w,fr,
    band_sources out w visible ?_,consumed_empty w visible⟩
  rw [←lanes]
  exact chains (!b)

/-- The actual result of the header scan. Rows witnessing the historical
partition and rows selected by the incidence indices have separate types. -/
structure ReachableScan (D : Directory) (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (u : Name) (b flip : Bool) (p : Point) (xs : List Point) (f : Heap) (start : Mem) where
  t : Mem
  work : ℕ
  v : Mem
  q : Mem
  s : Mem
  x : Data
  data : Data
  a : Anchors
  lo : Loc
  hi : Loc
  zs : List SiteData
  ys : List SiteData
  u' : Name
  m : ℕ
  gone : Finset ℕ
  patch : PatchRows (data.lane b) lo hi flip b xs
  run : (frontWindowRoutine flip).Runs start t work
    (C_core * volume I + C_win_space * (1+xs.length) + f.keys.card)
  scan : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone
  directory : DirStored10 D t.heap I.points
  handoff : ScanFrame t data ys f J G (x.reserve - archiveReserve (side zs b) + surcharge m)
  audit : ReleaseAudit (b:=b) q s t (side zs b) gone
  history : ∀ᶠ τ in levels, ScanHistory x data I J K G p a lo hi b flip xs patch τ
  charge : work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
    archiveReserve ys ≤ x.reserve + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) +
      C_win_res * ((DisjointCore.slots (side zs (!b)) + 33) / 34)
  payment : ∀ C (consumed : Finset Point),
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + extra_core * consumed.card + C * (1+xs.length) ↔
    work + surcharge m ≤ archiveReserve (side zs b) + extra_core * consumed.card +
      C * (1+xs.length)

private theorem charge_bound {w l r k z a n c d e : ℕ}
    (paid : w + l + r + k ≤ z + a * n + c) (le : c ≤ d * e) :
    w + l + r + k ≤ z + a * n + d * e := paid.trans (Nat.add_le_add_left le _)
theorem reachable_scan_runs {D : Directory} {cost : ℕ} {h : Heap}
    (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) (dir : DirStored10 D f I.points)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    Nonempty (ReachableScan D r I J K G u b flip p xs f s) := by
  obtain ⟨t,work,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,run,out,directory,paid⟩ :=
    frontWindowRoutine_physical rep fixed edit part cur root dir input
  obtain ⟨patch⟩ := lane_patch out
  refine ⟨⟨t,work,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,patch,run,out,directory,
    scan_frame out,scan_releases out,scan_history out edit patch,
    ?_,scanned_payment_iff out work⟩⟩
  exact charge_bound paid (scanned_surcharge out)

end DCH.Unified.Merger.PhysMergerStep
