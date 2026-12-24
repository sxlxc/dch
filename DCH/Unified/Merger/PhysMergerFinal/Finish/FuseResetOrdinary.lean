module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetColumns
public import DCH.Unified.Merger.SpineCore.ChordFace
import Mathlib.Tactic

/-! Previously enabled vertices under ordinary site columns already have a pin. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay Historical Set
variable {A J : Inputs} {dst : Data} {lab : Relabeled x dst} {job : Job}
  {us : List Loc} {tab : IncidentTable} {A' B' : Heap} {zz : SiteData}
  {C D : SpineCore.Columns}

variable {V : Finset Point} {a' e : SiteEnd S V H} {tab' : CandidateTable S} {u' : ℝ}

theorem ordinary_zone (sites : Sites tab' a' e) {r : Exchange.Record tab' V H}
    (mem : r ∈ Exchange.inside sites)
    (pos : u' ∈ Ico r.lo.point.1 r.hi.point.1) :
    u' ∈ Icc a'.point.1 e.point.1 ∧ u' ∈ forwardZone S V H := by
  induction sites with
  | done => contradiction
  | @step p q y cell tail ih =>
    have advance (m : r ∈ Exchange.inside tail) :
        u' ∈ Icc p.point.1 y.point.1 ∧ u' ∈ forwardZone S V H := by
      obtain ⟨⟨l,h⟩,zone⟩ := ih m
      exact ⟨⟨cell.width.le.trans l,h⟩,zone⟩
    cases cell with
    | reverse => exact advance mem
    | forward p q arc sound width =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨⟨pos.1,pos.2.le.trans tail.order⟩,sound.2 _ ⟨pos.1,pos.2.le⟩⟩
      exact advance m


theorem was_enabled (a : Graph x root base) (dir : BareDirection τ A x d)
    (legal : A.Legal) (mv : v ∈ x.lane d) (en : Enabled x v) : PinnedVertex τ A x d v := by
  have side := DisjointCoreFront.lane_side a mv
  cases tag : v.shortcut with
  | none => exact .inl (SpineCore.Seek.clear_vertex dir legal mv tag)
  | some i =>
    have mc := a.shortcut v (mem_all mv) i tag
    rw [side] at mc
    obtain ⟨cut,mcut,rfl⟩ := List.mem_map.mp mc
    obtain ⟨u,pair,diff⟩ := en.resolve_left (by simp [tag])
    rw [side] at pair
    exact .inr ⟨_,mcut,_,pair,by rw [tag] at diff;exact diff,tag⟩

theorem old_occupied (a : Graph x root base)
    (shape : Axis.Shape τ A x C) (cert : BareCertificate τ A x) (legal : A.Legal)
    (paired : History.Paired τ A x d) (pins : Pinned τ A x h C d)
    (mv : v ∈ x.lane d) (en : Enabled x v)
    (mz : zz ∈ spine x) (pol : zz.polarity = !d)
    (mem : (v.eval τ).1 ∈ Ico (C.lo zz) (C.hi zz)) :
    ∃ row, h.lookup v.cache = some row ∧ row 8 ≠ .nil := by
  have m : zz ∈ History.plain x (!d) := by
    rw [←shape.streams]; exact List.mem_filter.mpr ⟨mz,beq_iff_eq.mpr pol⟩
  obtain ⟨pair⟩ := paired
  obtain ⟨r,mr,hit⟩ := SpineCore.Seek.row_of pair.ordinary m
  obtain ⟨l,u⟩ := shape.bounds d _ m _ _ hit.low hit.high
  rw [l,u] at mem
  obtain ⟨pos,zone⟩ := ordinary_zone pair.archive mr mem
  exact coverage_of_pinned pins pair v mv (was_enabled a (cert.directions d) legal mv en) pos zone

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
