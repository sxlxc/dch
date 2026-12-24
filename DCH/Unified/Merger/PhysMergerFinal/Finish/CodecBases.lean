module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOrigins
import Mathlib.Tactic

/-! Directory membership and locator bindings after combining the revised body and index. -/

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


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

open CertRefine.PerturbBridge (wrap)
private theorem real_point {i : ℕ} (m : v.point ∈ DisjointCore.source J G d)
    (valid : v.base = none ↔ v.virtual = true) (e : i ∈ v.base) : v.point.pt ∈ J.points := by
  have off : v.virtual ≠ true := by intro eq;rw [valid.mpr eq] at e;contradiction
  unfold Loc.virtual at off
  cases d <;> simp only [DisjointCore.source,↓reduceIte,Bool.false_eq_true,wrap,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  all_goals
    rcases m with eq | (eq | (⟨p,mp,eq⟩ | eq)) | eq
    all_goals
      first
      | (rw [← eq];exact Tie.side_in (I:=J) (d:=false) mp)
      | (rw [← eq];exact Tie.side_in (I:=J) (d:=true) mp) | (rw [eq] at off;exact (off rfl).elim)


private theorem resulting_points {side : Bool} {L : List Point} (edit : LegalReplace I side p L) (legal : I.Legal) (gone : p ∉ L) :
    (I.replace side p L).points ⊆ I.points ∪ L.toFinset := by
  intro q m
  obtain ⟨j,u⟩ := Tie.side_cases m
  by_cases same : j = side
  · subst j
    obtain ⟨l,r,cut⟩ := Tie.split legal edit gone
    rw [cut.after] at u
    rcases List.mem_append.mp u with x|x
    · rcases List.mem_append.mp x with z|z
      · exact Finset.mem_union_left _ (Tie.side_in (d:=side) (by rw [cut.old];exact List.mem_append_left _ z))
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr z)
    exact Finset.mem_union_left _ (Tie.side_in (d:=side)
      (by rw [cut.old];exact List.mem_append_right _ (.tail _ x)))
  rw [show j = !side by revert same;cases j <;> cases side <;> decide,Solo.other_after] at u
  exact Finset.mem_union_left _ (Tie.side_in u)


theorem included (edit : PerturbedEdit I K b p pkt J G false) :
    J.points ⊆ I.points ∪ pkt.toFinset := by
  cases edit with
  | replace legal _ edit gone => exact resulting_points edit legal gone

include w pro
theorem Repaired.bases (prior : AtGraph D root I K u k h x)
    (dir : DirStored10 D f (I.points ∪ pkt.toFinset))
    (input : Supplied D f (s.reg (Codec.front 1)) false pkt)
    (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (raw : GraphRows.Raw (Codec.candidate x y ll rr stream) root seat
      (finalHeap win D I J G u' p q))
    (graph : Graph (Codec.candidate x y ll rr stream) root base) :
    Bases D J (Codec.candidate x y ll rr stream) (GraphRows.placed (Codec.candidate x y ll rr stream)
      root seat (finalHeap win D I J G u' p q)) := by
  have eligible := included w.prepared.inside.call
  refine ⟨?_,fun _ l _ r => dir.2 (eligible l) (eligible r),?_⟩
  · intro r m hit
    obtain ⟨_,rd,_⟩ := dir.1 _ (eligible m)
    rw [GraphRows.placed,GraphRows.mapped_keys,←raw.cover,finalHeap,Hull.Window.heap,
      updField_keys,Hull.domain,←pro.mask.keys,Finmap.mem_keys] at hit
    exact w.split.sep _ hit (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨_,_,_,_,_,old,_⟩ := prior
  intro v m i e
  obtain ⟨d,mv⟩ : ∃ d, v ∈ (Codec.candidate x y ll rr stream).lane d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  have src : v.point ∈ DisjointCore.source J G d := by
    rw [←logic.sources]; exact List.mem_map_of_mem mv
  constructor
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mv
    exact real_point src ((graph.lanes d).cells j hj).2.1 e
  rcases w.parts mv with ⟨known,_⟩|⟨_,fresh⟩
  · exact (old.realBase v (inAll known) i e).2
  rw [(w.birth fresh).2.2 _ input] at e
  unfold InitLane.baseOf at e
  split at e
  · contradiction
  exact (Option.some.inj e).symm

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
