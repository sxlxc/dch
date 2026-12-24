module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetCoverage
public import DCH.Unified.Merger.SpineCore.LocateLevel
import Mathlib.Tactic

/-! Every refreshed mark keeps both directions of the pin invariant. -/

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



open SpineCore SpineCore.Init Overlay
variable {A J : Inputs} {dst : Data} {lab : Relabeled x dst} {job : Job}
  {us : List Loc} {tab : IncidentTable} {A' B' : Heap} {zz : SiteData}
  {C D : SpineCore.Columns}

variable {G : Finset Point} {name : TieBookWrapper.Name}

theorem AdjacentRun.Processed.pins
    (p : AdjacentRun.Processed x (rinse h us) root job.lane us dst g t gone)
    (st : Chord.State x root h) (old : Graph x root base) (new_ : Graph dst root f)
    (logic : BareLogical x J G name) (after_ : BareLogical dst J G name)
    (span : x.lane job.lane = pre ++ us ++ tail)
    (eligible : Covered (fun τ => painted τ J G) x job us)
    (original : ∀ᶠ τ in levels, Geometry τ (painted τ J G) x h
      (Axis.columns τ (painted τ J G) x)) :
    ∀ᶠ τ in levels, Assigned dst τ (Axis.columns τ (painted τ J G) dst) (repinned job us g) ∧
      ∀ d, Pinned τ (painted τ J G) dst (repinned job us g)
        (Axis.columns τ (painted τ J G) dst) d := by
  obtain ⟨r,marks⟩ := p.marked st span
  have pair : ∀ᶠ τ in levels, ∀ d, History.Paired τ (painted τ J G) x d :=
    eventually_all.mpr (History.from_bare logic)
  have next : ∀ᶠ τ in levels, ∀ d, History.Paired τ (painted τ J G) dst d :=
    eventually_all.mpr (History.from_bare after_)
  filter_upwards [pair,next,logic.geometry,after_.cert,SpineCore.Seek.nested logic.legal G,
    eligible.over,original] with τ left right input cert' nested cover geo
  obtain ⟨pad,cert,_⟩ := input
  obtain ⟨_,_,nest⟩ := nested
  have shape := Axis.shape cert pad nest (left true).some
  have out := Axis.shape cert' pad nest (right true).some
  have cols := r.columns shape out left right
  have pins := p.assigned st old new_ span marks cols cover geo.assigned
  refine ⟨pins,fun d => pinned_of_assigned cert' pad out pins ?_⟩
  exact p.covers st old new_ span marks cols cert cert' pad shape out (left d) (geo.pins d)

theorem cache_headers (st : Chord.State dst root g)
    (pins : Assigned dst τ D (repinned job us g)) :
    ∀ v ∈ dst.all, ∃ row, (repinned job us g).lookup v.cache = some row ∧
      (row 8 = .nil ∨ ∃ z ∈ spine dst, row 8 = .ptr z.addr) := by
  intro v mv
  have old : ∃ row, g.lookup v.cache = some row := by
    rcases List.mem_append.mp mv with m|m <;>
      obtain ⟨_,rd,_⟩ := (cache st m).1 <;> exact ⟨_,rd⟩
  obtain ⟨_,lk⟩ := old
  obtain ⟨_,rd,_⟩ := putPins_read (job:=job) (vs:=anchors us) lk
  refine ⟨_,rd,(pins _ mv _ rd).imp_right ?_⟩
  rintro ⟨_,z,mz,ptr,_⟩
  exact ⟨_,mz,ptr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
