module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPeriod
import Mathlib.Tactic

/-! All required pins survive. A newly inserted point is shielded by a cut, and can never be its first covered point. -/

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

variable
  (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
  (unique : ((Codec.candidate x y ll rr stream).ids root).Nodup)

include w pro unique

theorem Repaired.coverage :
    ∀ᶠ τ in levels, Certificate τ (painted τ J G) (Codec.candidate x y ll rr stream) →
      (∀ d, PinCoverage τ (painted τ I K) x h d) →
      ∀ d, PinCoverage τ (painted τ J G) (Codec.candidate x y ll rr stream)
        (finalHeap win D I J G u' p q) d := by
  have inside := w.prepared.inside
  have previous := Filter.eventually_all.mpr (History.from_logical inside.layout.logical)
  filter_upwards [w.covers,inside.call.geometry,previous] with τ cover step old
  obtain ⟨view,⟨guard⟩,m⟩ := cover
  have same := ticket_other step.1 (by simp : (!b) ≠ b)
  intro cert pins d P v mv active pos zone
  have clipped : ClippedChain ((painted τ J G).side d).toFinset (y.family τ d) =
      ClippedChain ((painted τ I K).side d).toFinset (x.family τ d) := by
    rw [inside.buried.family w.prepared.model]
    by_cases side : d = b
    · subst d
      rw [ClippedChain,m.same]
      rfl
    rw [ticket_other step.1 side]
  obtain ⟨mem,req,ne⟩ := w.pinned_required mv cert clipped active
  have need : Needed ((painted τ J G).side (!d)).toFinset ((painted τ J G).side d).toFinset
      (y.family τ d) (v.eval τ).1 := ⟨P.e,P.f,pos,zone⟩
  rw [inside.buried.family w.prepared.model] at need
  have early : Needed ((painted τ I K).side (!d)).toFinset ((painted τ I K).side d).toFinset
      (x.family τ d) (v.eval τ).1 := by
    by_cases side : d = b
    · subst d
      rw [←same]
      exact m.needed need
    have opp : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
    rw [opp,Bool.not_not] at need
    rw [opp,Bool.not_not,←same]
    exact m.needed_reverse (m.prelude guard) need
  obtain ⟨Q⟩ := old d
  obtain ⟨e,f,range,below⟩ := early
  obtain ⟨row,read,nonempty⟩ := pins d Q v mem req
    ⟨(Q.range e).1.trans range.1,range.2.trans (Q.range f).2⟩ below
  obtain ⟨r,lk,eq⟩ := w.preservePin pro unique mv mem ne read
  exact ⟨r,lk,by rwa [eq]⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
