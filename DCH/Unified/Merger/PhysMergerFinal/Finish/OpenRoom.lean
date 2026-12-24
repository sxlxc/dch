module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReceipt
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSpace
import Mathlib.Tactic

/-! Border requests use linear extra space in the edited input and packet. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
open MergerCharges

namespace EnclosedSpan.SweepEdges
variable {g : Heap} {x w : SiteData} {ys : List SiteData} {time : ℕ}
  {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {finalX : Data} {c' e' : ℝ}
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x

open SplitterFast (fastSplitter)
open CertRefine.PerturbBridge (wrap)
set_option maxRecDepth 16384

def openRoom := (6+fastSplitter.C)*128 + fastSplitter.C*128 + 512

theorem lane_size (job : Work root I J K G u b flip p xs h f src out) (d : Bool) :
    (job.data.lane d).length ≤ 8 * (volume I + xs.length) := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  have prev : (job.x.lane d).length ≤ job.x.all.length := by
    rw [Data.all,List.length_append]
    cases d
    · exact Nat.le_add_right ..
    exact Nat.le_add_left ..
  have le := prev.trans slab.logical.size
  by_cases eq : d = b
  · subst d
    obtain ⟨l,r,before,after⟩ := job.post.model.span
    have len := job.patch_length
    rw [after]
    rw [before] at le
    simp only [List.length_append,List.length_cons,List.length_nil] at le ⊢
    omega
  have : d = !b := by cases b <;> cases d <;> simp_all only [Bool.not_false,Bool.not_true,
    not_true_eq_false]
  rw [this,job.post.model.other,← this]
  omega

theorem edited_size (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :
    (edited job τ).card ≤ 8 * (volume I + xs.length) := by
  obtain ⟨_,⟨ctx,_⟩⟩ := job.ordered.exists
  have src : (job.data.lane b).map Loc.point = DisjointCore.source J G b := (ctx.lanes b).1
  have eq : ((painted τ J G).side b).length = (DisjointCore.source J G b).length := by
    cases b <;> simp [painted,PosState.painted,Inputs.side,DisjointCore.source,wrap,Rim.Frame.pad,Rim.Frame.left,
      Rim.Frame.right,Rim.Ends.wrap]
  apply (List.toFinset_card_le _).trans
  rw [eq,←src,List.length_map]
  exact lane_size job b

private theorem room_calc {n S L R C : ℕ} (hn : 1 ≤ n) (l : L ≤ 8*n)
    (r : R ≤ 8*n) (s : S ≤ 8*n) :
    (6+C)*(1+L+2*(2*S+1))+6+C*(1+L+2*(2*S+1))+10*(2*S+1)+10+2*R ≤
      ((6+C)*128+C*128+512)*n := by
  rw [Nat.add_mul _ 512,Nat.add_mul _ (C*128),Nat.mul_assoc,Nat.mul_assoc C]
  have q : 1+L+2*(2*S+1) ≤ 128*n := by omega
  have a := Nat.mul_le_mul_left (6+C) q
  have b := Nat.mul_le_mul_left C q
  omega

theorem opening_room (job : Work root I J K G u b flip p xs h f src out) (τ : Params) (g : Heap) :
    g.keys.card + 1 ≤ g.keys.card + openRoom * (volume I + xs.length) ∧
    demand g job.data b (edited job τ) ≤ g.keys.card + openRoom * (volume I + xs.length) := by
  have hn : 1 ≤ volume I + xs.length := by unfold TieBookWrapper.volume;omega
  have n := room_calc (C:=fastSplitter.C) hn (lane_size job b)
    (lane_size job (!b)) (edited_size job τ)
  simp only [demand,Refine.peak,openRoom]
  omega

variable {legalLeft legalRight : Bool} {vs : List Loc}
  {u₁ u₂ : Loc} {start finish : Word} {limit : ℕ} {g' : Heap}

theorem MachineArc.Space.local_room
    (input : PreparedArc job τ legalLeft legalRight g' x w vs p₁ p₂ u₁ u₂ start finish)
    (g : Heap) :
    MachineArc.Space job τ g x w vs (g.keys.card + openRoom * (volume I + xs.length)) := by
  refine ⟨?_,(opening_room job τ g).2⟩
  have n : 1 ≤ volume I + xs.length := by unfold TieBookWrapper.volume;omega
  have len := input.recipe.interval.sub.length_le.trans (lane_size job b)
  simp only [List.length_append] at len
  have low : x.entries.length ≤ x.inner.length := by
    rw [SiteData.entries,List.length_zip,List.length_map]
    exact min_le_right _ _
  have high : w.entries.length ≤ w.inner.length := by
    rw [SiteData.entries,List.length_zip,List.length_map]
    exact min_le_right _ _
  have count : 1+x.entries.length+vs.length+w.entries.length ≤ 128*(volume I+xs.length) := by omega
  have bound := Nat.mul_le_mul_left fastSplitter.C count
  simp only [mergePeak,Store.size,openRoom]
  rw [Nat.add_mul _ 512,Nat.add_mul _ (fastSplitter.C*128),Nat.mul_assoc fastSplitter.C]
  omega

end EnclosedSpan.SweepEdges
end DCH.Unified.Merger.PhysMergerFinal.Finish
