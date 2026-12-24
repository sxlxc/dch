module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDirection
import Mathlib.Tactic

/-! The measured owner searches, interval replacement and fresh packet records produce the new bridge certificate. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


include w
theorem Repaired.cuts : y.cuts = x.cuts := by
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨_,_,_,_,phase,_,cuts⟩ := survey.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := phase.prior
  exact cuts.trans link.cuts

theorem Repaired.birth (m : v ∈ vs) :
    v.incident = none ∧ v.point.pt ∈ pkt ∧
    ∀ D, Supplied D f (s.reg (front 1)) false pkt → v.base = InitLane.baseOf D v.point := by
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨_,_,_,_,phase,_⟩ := survey.phase
  obtain ⟨_,_,⟨_,_,_,_,pkt',link⟩,_⟩ := phase.prior
  have birth := link.birth v m
  rw [pkt'] at birth
  exact birth

theorem Repaired.parts (m : v ∈ y.lane d) :
    v ∈ x.lane d ∧ v ≠ a.pivot ∨ d = b ∧ v ∈ vs := by
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨_,_,_,_,phase,lane,_⟩ := survey.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := phase.prior
  rw [lane] at m
  exact link.parts m

theorem Repaired.unanchored (old : x.Unanchored) : y.Unanchored := by
  intro v mv
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  rcases w.parts m with ⟨m,_⟩|⟨_,m⟩
  · exact old v (inAll m)
  exact (w.birth m).1

theorem Repaired.certificate (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
    (old : x.Unanchored)
    (plain : ∀ᶠ τ in levels, ∀ d, Ordinary (Codec.candidate x y ll rr stream) τ (painted τ J G) d) :
    ∀ᶠ τ in levels, Certificate τ (painted τ J G) (Codec.candidate x y ll rr stream) := by
  have directions := eventually_all.mpr (w.direction (stream:=stream))
  filter_upwards [directions,plain,rimSplice w.prepared.inside.call pro.rim.2.2.2.2,
    w.bridges (stream:=stream),w.all_edges] with τ dirs ordinary rim bridges edges
  refine ⟨fun d => dirs d (ordinary d),?_,bridges,.inr (w.unanchored old),?_⟩
  · obtain ⟨l,m,n,e,order⟩ := rim
    rw [e,List.map_append,List.map_append,order]
  intro z mz o mo
  have member : o ∈ DisjointCoreFront.owners (Codec.candidate x y ll rr stream) :=
    List.mem_filterMap.mpr ⟨_,mz,mo⟩
  rw [owners_candidate] at member
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp member
  exact (edges v mv).1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
