module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProgress
public import DCH.Unified.Merger.PhysMergerFinal.Border.RetagColumns
public import DCH.Unified.Merger.DisjointCore.Unspaced
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open MarkerGap Exchange
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


variable {y src old : Data} {J : Inputs} {I : Params → Inputs}

theorem Relabeled.plain (p : Relabeled x y) (d : Bool) :
    History.plain y d = (History.plain x d).map (Incident.site p.tags) := by
  rw [History.plain,History.plain,p.serial,List.filter_map]
  simp [Incident.site,Function.comp_def]

theorem relabeled_rows {tab : CandidateTable S} {rs : List (Exchange.Record tab T H)}
    (valid : List.Forall₂ (History.Corresponds τ) rs ss) (tags : Relabel.Links) :
    List.Forall₂ (History.Corresponds τ) rs (ss.map (Incident.site tags)) := by
  induction valid with
  | nil => exact .nil
  | @cons r z _ _ row _ ih =>
    refine .cons ⟨Border.Sequence.retag_match row.low,Border.Sequence.retag_match row.high,?_⟩ ih
    change (z.inner.map (Relabel.loc tags)).map (Loc.eval τ) = _
    rw [List.map_map]
    exact row.points

theorem relabeled_pair (lab : Relabeled x y)
    (pair : History.Pair τ S T H R (History.plain x (!d)) (History.plain x d)) :
    Nonempty (History.Pair τ S T H R (History.plain y (!d)) (History.plain y d)) := by
  rw [lab.plain,lab.plain]
  exact ⟨{pair with
    ordinary := relabeled_rows pair.ordinary _
    opposite := relabeled_rows pair.opposite _}⟩

theorem relabeled_archive (lab : Relabeled x y)
    (space : ArchiveSpacing τ S T H (History.plain x d)) :
    ArchiveSpacing τ S T H ((y.archive d).filter fun z => z.owner.isNone) := by
  obtain ⟨Q,X,names,all_,density⟩ := space
  refine ⟨Q,X,?_,all_,density⟩
  rw [←History.plain_origins,lab.plain,names]
  simp [archiveOrigins,List.filter_map,Incident.site,Incident.bound,Function.comp_def,
    Relabel.loc,Loc.eval,List.map_map]
  rfl

def directed (d : Bool) (js : List Job) := js.filter fun j => j.lane == d

def PairOn (τ : Params) (J : Inputs) (old x : Data) (d : Bool) :=
  Nonempty (History.Pair τ (J.side (!d)).toFinset (J.side d).toFinset
    (old.family τ d) (old.family τ (!d)) (History.plain x (!d)) (History.plain x d))

def Planned (τ : Params) (J : Inputs) (old x : Data) (js : List Job) :=
  (∀ d, PairOn τ J old x d) ∧
  ∀ d, Schedule τ x d (J.side (!d)).toFinset (J.side d).toFinset
    (old.family τ d) (x.family τ d) (directed d js)

structure Running (τ : Params) (J : Inputs) (old src x : Data) (js : List Job) : Prop where
  original : ∀ d, PairOn τ J old src d
  progress : ∀ d, Progress τ src d (J.side (!d)).toFinset (J.side d).toFinset
    (old.family τ d) (src.family τ d) (x.family τ d) (directed d js)

theorem Planned.start (p : Planned τ J old x js) (geo : ∀ d, Tracked x J τ d) :
    Running τ J old x x js :=
  ⟨p.1,fun d => (p.2 d).begin (geo d).active (geo d).apart⟩

theorem Running.paired (p : Running τ J old src x js) (lab : Relabeled src x) :
    ∀ d, History.Paired τ J x d := by
  intro d
  obtain ⟨pair⟩ := p.original d
  have cur := (p.progress d).protected
  have rev := (p.progress (!d)).protected
  rw [Bool.not_not] at rev
  obtain ⟨first⟩ := Border.renewed pair (Border.protect pair cur) (Finset.Subset.refl _)
  obtain ⟨back,_,_⟩ := Border.rotated first
  obtain ⟨second⟩ := Border.renewed back (Border.protect back rev) (Finset.Subset.refl _)
  obtain ⟨done,_,_⟩ := Border.rotated second
  exact relabeled_pair lab done

theorem Running.done (p : Running τ J old src x []) (lab : Relabeled src x) :
    SpacingAt τ J x := by
  intro d
  have empty := (p.progress (!d)).done
  rw [Bool.not_not] at empty
  exact relabeled_archive lab empty

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
