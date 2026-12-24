module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRoutes
import Mathlib.Tactic

/-! Mask incoming bypasses and obtain a complete tagged search lane on the physical tape. -/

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
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

include w
theorem Linked.parts (mv : v ∈ y.lane d) :
    (v ∈ x.lane d ∧ v ≠ a.pivot) ∨ (d = b ∧ v ∈ vs) := by
  obtain ⟨_,_,live,_⟩ := w.graph
  obtain ⟨pre,tail,span,now⟩ := w.model.span
  by_cases side : d = b
  · subst d
    by_cases fresh : v ∈ vs
    · exact .inr ⟨rfl,fresh⟩
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    have ne := (mem_remaining.mp (outside_span live.graph span rem)).2
    exact .inl ⟨by simp [span];simp at rem;tauto,ne⟩
  have opp : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [opp,w.model.other,←opp] at mv
  refine .inl ⟨mv,?_⟩
  rintro rfl
  exact side ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

theorem Linked.source (mv : v ∈ y.lane d) : v ∈ remaining x a.pivot ∨ v ∈ vs :=
  (w.parts mv).imp (fun m => mem_remaining.mpr ⟨inAll m.1,m.2⟩) And.right

theorem Linked.tagged (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final)
    (snap : Snapshot x lo a.pivot hi root ws)
    (bl : Blanked final done_ (damageMask x a.pivot false tab ws)) (d : Bool) :
    ∃ j, Tagged done_ (y.lane d) j := by
  obtain ⟨_,_,live,_⟩ := w.graph
  have reduce : Reduced (damageMask x a.pivot false tab ws)
      (laneHeap a (tab a.pivot) h patch lo hi e) done_ (y.lane d) := by
    intro v mv p q u w' rd
    obtain ⟨off,idx⟩ := w.node (w.source mv)
    apply reduced_node bl ((mask.keep off).trans rd) rfl
    intro j hit
    obtain ⟨_,mz,⟨_,ok⟩|⟨eq,_⟩⟩ := reaches live.graph hit
    · exact ok
    exact (idx _ mz eq).elim
  obtain ⟨pre,tail,span,now⟩ := w.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  by_cases side : d = b
  · subst d
    have chain := w.oldTagged b
    have free := no_jump (tab:=tab) live.graph w.inside.layout.logical (inAll mp) snap chain
    have old : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
    rw [old] at chain free
    rw [now] at reduce ⊢
    have o := w.join
    have view : ViewJoined h (stripped a (tab a.pivot) h) patch (remaining x a.pivot) vs
        lo hi e (fun _ => False) := by
      refine ⟨⟨?_,o.old.nodes,o.old.apart⟩,o.patch,o.path,o.sep,o.dis,o.left,o.right,o.ends⟩
      intro u mu
      obtain ⟨stored,idx,ok,apart⟩ := o.old.stored _ mu
      exact ⟨stored,idx,.of ok,apart⟩
    exact reduced_changed view chain free (outside_span live.graph span) reduce
  have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [w.model.other] at reduce ⊢
  have away {v w} (mv : v ∈ x.lane (!b)) (mw : w ∈ x.lane b) : v ≠ w := by
    rintro rfl
    exact side ((lane_side live.graph mv).symm.trans (lane_side live.graph mw))
  apply reduced_tagged (w.join.unchanged (w.oldTagged (!b)) ?_ ?_) reduce
  · exact fun v mv => mem_remaining.mpr ⟨inAll mv,away mv mp⟩
  intro v mv
  have off {w} (mw : w ∈ x.lane b) := mt (nodeInj live.graph (inAll mv) (inAll mw)).mp (away mv mw)
  exact ⟨off (by simp [span]),off (by simp [span])⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
