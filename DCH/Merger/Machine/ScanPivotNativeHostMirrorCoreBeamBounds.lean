module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamRefresh
import Mathlib.Tactic

/-! Paper Lemma 15 keeps both surviving exits inside their former construction site. The same stationary source link applies to the new certificate, even though its ray endpoints have changed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

local notation "initial_" => InitialEnd X T (discretize T G) G
variable {end_ : InitialEnd X T (discretize T G) G}

variable {V : Finset Point} {tab : CandidateTable X}
local notation "prior_" => SiteEnd X V G
local notation "edited_" => Updated T (discretize T G) G
local notation "old_" => PointCertificate X V G
variable {l m n : SiteEnd X V G} {addr : SiteEnd X V G→ℕ}

theorem retraction (before : old_) (now : ray_) (eq : before.origin=now.origin)
    (shrink : upperClosure T⊆upperClosure V) :
    before.left.1≤now.left.1 ∧ now.right.1≤before.right.1 := by
  have inside : now.interval⊆before.interval := by
    rw [←now.extent_eq,←before.extent_eq]
    obtain ⟨p,r,_⟩ := before
    obtain ⟨q,t,_⟩ := now
    change p=q at eq
    subst q
    exact extentAfterReplaceSubset r t G Subset.rfl shrink
  have w := now.origin_mem.1.trans now.origin_mem.2
  exact ⟨(inside (show now.left.1∈now.interval from ⟨le_rfl,w⟩)).1,
    (inside (show now.right.1∈now.interval from ⟨w,le_rfl⟩)).2⟩

theorem extents (cell : Historical.Cell tab l m) : l.toRight.1≤m.point.1 ∧ l.point.1≤m.toLeft.1 := by
  have le : l.toRight.1≤m.toLeft.1 := by
    cases cell with
    | forward l m a => exact l.exits_ordered m a.valid.2.1
    | reverse e f gap => exact gap.le
  have lBound : l.point.1≤l.toRight.1 := by cases l with
    | selected p => exact p.origin_mem.2
    | equality => exact le_rfl
  have mBound : m.toLeft.1≤m.point.1 := by cases m with
    | selected p => exact p.origin_mem.1
    | equality => exact le_rfl
  exact ⟨le.trans mBound,lBound.trans le⟩

def BackedAt (h : Storage) (addr : prior_→ℕ) (l : prior_) :=
  ∀c,l=.selected c → ∃j,read h (addr l) 0=some (.ptr j) ∧
    Direct.Junction.decode h j=some (CandidateWindow.view (rayRow c))

theorem former {a : edited_ l} {c : ray_} (ok : a.current=.fixed (.selected c)) :
    ∃o : old_,l=.selected o ∧ o.origin=c.origin := by
  cases a with
  | selected o f =>
    cases f with
    | retains b same =>
      change InitialEnd.fixed (.selected b)=InitialEnd.fixed (.selected c) at ok
      exact ⟨o,rfl,(SiteEnd.selected.inj (InitialEnd.fixed.inj ok)) ▸ same⟩
    | inverted => cases ok
  | lost => cases ok
  | equality => cases ok

theorem source {a : edited_ l} {c : ray_} (ok : a.current=.fixed (.selected c))
    (stored : BackedAt h addr l) : SourceAt h (addr l) c := by
  obtain ⟨o,eq,same⟩ := former ok
  obtain ⟨j,read_,data⟩ := stored o eq
  exact ⟨j,read_,data.trans (congrArg some (canonical same.symm))⟩


theorem stationed (cell : Historical.Cell tab l m)
    (a : edited_ l) (b : edited_ m)
    (left : BackedAt h addr l) (right : BackedAt h addr m)
    (shrink : upperClosure T⊆upperClosure V) :
    Retained h (addr l) l.point.1 m.point.1 true a.current ∧
    Retained h (addr m) l.point.1 m.point.1 false b.current := by
  obtain ⟨boundL,boundR⟩ := extents cell
  refine ⟨⟨fun _ eq => source eq left,?_,congrArg Prod.fst a.point⟩,
    ⟨fun _ eq => source eq right,?_,congrArg Prod.fst b.point⟩⟩
  · intro c present
    obtain ⟨o,rfl,same⟩ := former present
    exact ⟨(congrArg Prod.fst same).trans_le c.origin_mem.2,(retraction o c same shrink).2.trans boundL⟩
  intro c present
  obtain ⟨o,rfl,same⟩ := former present
  exact ⟨boundR.trans (retraction o c same shrink).1,c.origin_mem.1.trans_eq (congrArg Prod.fst same.symm)⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
