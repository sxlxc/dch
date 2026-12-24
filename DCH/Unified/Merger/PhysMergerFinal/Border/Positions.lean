module
public import DCH.Unified.Merger.PhysMergerFinal.Border.OrdinaryPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


variable {raw : List (SiteBand S T H)} {z₀ : SiteData}
  {js : List (Refine.Job S T H)}

def CorrectLane (τ : Params) (S : Finset Point) (z : SiteData) :=
  z.inner.map (Loc.eval τ) = closedPart (UpperChain S) (z.lo.vertex.eval τ).1
    (z.hi.vertex.eval τ).1

theorem low_test {x : Point} (m : x ∈ upperVertices S) (read : l.matches τ false p) :
    (p.point.1 ≤ x.1 ↔ (l.vertex.eval τ).1 ≤ x.1) := by
  cases p with
  | selected c => rw [read.2.1];rfl
  | equality e =>
    have eq : l.vertex.eval τ = e.r := read.2.1
    rw [eq]
    exact ⟨fun le => e.edge.2.2.2 _ m (e.column.1.trans_le le),
      fun le => e.column.2.le.trans le⟩

theorem high_test {x : Point} (m : x ∈ upperVertices S) (read : l.matches τ true p) :
    (x.1 ≤ p.point.1 ↔ x.1 ≤ (l.vertex.eval τ).1) := by
  cases p with
  | selected c => rw [read.2.1];rfl
  | equality e =>
    have eq : l.vertex.eval τ = e.l := read.2.1
    rw [eq]
    refine ⟨fun le => le_of_not_gt fun lt => ?_,fun le => le.trans e.column.1.le⟩
    exact (le.trans_lt e.column.2).not_ge (e.edge.2.2.2 _ m lt)

theorem closed_positions (lo : z₀.lo.matches τ false p) (hi : z₀.hi.matches τ true q) :
    closedPart (UpperChain S) p.point.1 q.point.1 =
      closedPart (UpperChain S) (z₀.lo.vertex.eval τ).1 (z₀.hi.vertex.eval τ).1 := by
  apply List.filter_congr
  intro x m
  simp only [mem_Icc,low_test (mem_upperChain.mp m) lo,high_test (mem_upperChain.mp m) hi]

theorem closed_valid (run : Refine.Reports W js rs) (ready : PreparedJobs x sd τ js) :
    ∀ b ∈ closedBands rs, b.Valid := by
  induction run with
  | nil => simp [closedBands]
  | @cons j r js rs trace more ih =>
    intro b mb
    rw [closedBands,List.map_cons,List.sum_cons,Multiset.mem_add] at mb
    rcases mb with here|later
    · have good := (trace.certificate (ready _ List.mem_cons_self).2.2).2
      suffices ∀ ds : List (StoredBand S T H), b ∈ (ds.map normals).sum → b ∈ ds from
        (good b (this _ here)).1
      intro ds
      induction ds with
      | nil => simp
      | cons d ds step =>
        rw [List.map_cons,List.sum_cons,Multiset.mem_add,List.mem_cons]
        exact Or.imp (by cases d <;> simp [normals]) step
    exact ih (fun k m => ready k (.tail _ m)) b later

theorem correct_lane (run : Refine.Reports W js rs) (ready : PreparedJobs x sd τ js)
    (parked : ∃ ds : List (StoredBand S T H), (ds : Multiset _) = closedBands rs ∧
      List.Forall₂ (Refine.Matches τ) ds ss) :
    ∀ z ∈ ss, CorrectLane τ S z := by
  obtain ⟨ds,eq,hits⟩ := parked
  have all : ∀ d ∈ ds, d.Valid := by
    intro d m
    exact closed_valid run ready d (eq ▸ Multiset.mem_coe.mpr m)
  clear eq
  induction hits with
  | nil => simp
  | @cons d z tail zs hit _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · have valid := all d List.mem_cons_self
      cases d with
      | inverted => contradiction
      | normal => exact hit.2.2.1.trans (valid.1.points.trans (closed_positions hit.1 hit.2.1))
    exact ih (fun k mk => all k (.tail _ mk)) y m

end DCH.Unified.Merger.PhysMergerFinal.Border
