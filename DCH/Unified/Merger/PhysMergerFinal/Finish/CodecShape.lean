module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecReflect
import Mathlib.Tactic

/-! The old spine, with the same columns, remains a valid description of the new certificate. -/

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


open SpineCore.Init

include w
theorem Repaired.shape :
    ∀ᶠ τ in levels, ∀ {C : Columns}, SpineCore.Geometry τ (painted τ I K) x h C →
      Axis.Shape τ (painted τ J G) (Codec.candidate x y ll rr stream) C := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,_,ov⟩ := inside.layout.physical
  have previous := Filter.eventually_all.mpr (History.from_logical inside.layout.logical)
  filter_upwards [w.covers,inside.call.geometry,previous,
      TieBookWrapper.padded inside.call.pivot.2.2.2 G] with τ cover step old pad
  obtain ⟨view,_,m⟩ := cover
  have same := ticket_other step.1 (by simp : (!b) ≠ b)
  intro C geo
  refine ⟨by rw [candidate_spine];exact ov.nonempty,
    fun d => by rw [candidate_spine,candidate_plain];exact ov.streams d,?_,?_⟩
  · exact ⟨by rw [candidate_spine];exact geo.order.width,
      by rw [candidate_spine];exact geo.order.sorted,
      by rw [candidate_spine];exact geo.order.adjacent⟩
  intro d
  obtain ⟨pair⟩ := old d
  have gp : GeneralPosition (((painted τ J G).side (!d)).toFinset ∪
      ((painted τ J G).side d).toFinset : Finset Point) := by
    cases d
    · rw [Finset.union_comm];exact pad.general
    exact pad.general
  have dis : Disjoint ((painted τ J G).side (!d)).toFinset ((painted τ J G).side d).toFinset := by
    cases d
    · exact pad.apart.symm
    exact pad.apart
  rw [candidate_plain]
  change Reflects τ _ _ (y.family τ d) _ C
  rw [inside.buried.family w.prepared.model]
  refine LiftsAt.reflect ?_ pair gp dis (geo.bounds d)
  by_cases side : d = b
  · subst d
    rw [←same]
    exact m.lifting
  have opp : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  rw [opp,Bool.not_not,←same]
  exact m.reverse_lifting

variable
  (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
  (unique : ((Codec.candidate x y ll rr stream).ids root).Nodup)

include w pro unique

theorem Repaired.geometry
    (cert : ∀ᶠ τ in levels, Certificate τ (painted τ J G) (Codec.candidate x y ll rr stream))
    (owner : ∀ᶠ τ in levels, ∀ {C : Columns}, OwnerLinks τ (painted τ I K) x h C →
      OwnerLinks τ (painted τ J G) (Codec.candidate x y ll rr stream)
        (finalHeap win D I J G u' p q) C) :
    ∀ᶠ τ in levels, ∀ A, Certificate τ A (Codec.candidate x y ll rr stream) →
      ∃ C, SpineCore.Geometry τ A (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q) C := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,_,ov⟩ := inside.layout.physical
  filter_upwards [w.shape (stream:=stream), w.coverage pro unique, cert, owner, ov.geometry,
    inside.layout.logical.cert,TieBookWrapper.padded inside.call.pivot.2.2.2 G]
    with τ shape covered cert owner geo before pad A ca
  obtain rfl := Axis.same_input ca cert
  obtain ⟨C,old⟩ := geo _ before
  have result := shape old
  have pins := w.assigned pro unique old.assigned (E:=C)
    (fun z mz => ⟨z,by rwa [candidate_spine],rfl,rfl,rfl,rfl⟩)
  have keep := covered cert (fun d => coverage_of_pinned (old.pins d))
  exact ⟨C,result.order,result.bounds,fun d => pinned_of_assigned cert pad result pins (keep d),
    owner old.owners,pins⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
