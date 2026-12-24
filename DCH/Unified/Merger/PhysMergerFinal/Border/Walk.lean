module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Launch
public import DCH.Unified.Merger.TwoPhaseEngine.CursorLimit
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

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


open TwoPhaseEngine.Cursor (Marked Walk along Model Physical)
open Set
variable {u w : Loc} {n : ℕ}
local notation "outer" => UpperChain (discretize T H)
local notation "count" => DCH.Merger.closedColumns

theorem count_points {xs : List Point} {l r : ℝ} (nd : xs.Nodup)
    (sub : ∀ z ∈ xs, z ∈ ClippedChain T H ∧ z.1 ∈ Icc l r) :
    xs.length ≤ count outer l r := by
  rw [←List.toFinset_card_of_nodup nd,DCH.Merger.closedColumns,List.countP_eq_length_filter]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro z m
  obtain ⟨mem,range⟩ := sub z (List.mem_toFinset.mp m)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨mem_upperChain.mpr (by simpa only [ClippedChain,upperVertices,discretize_exact] using mem),
      decide_eq_true range⟩)

theorem west {goal : ℝ} (walk : Marked false T H n (u.eval τ) (lo.eval τ))
    (range : ∃ v ∈ UpperChain T, v.1 ≤ goal)
    (narrow : count outer goal (u.eval τ).1 < n) : (lo.eval τ).1 ≤ goal := by
  rcases walk.2 with last|⟨xs,len,ord,inside⟩
  · obtain ⟨v,m,lt⟩ := range
    exact (neg_le_neg_iff.mp (last _ m)).trans lt
  by_contra! bad
  have nd : xs.Nodup := ord.imp fun h e => h.ne (by rw [e])
  apply narrow.not_ge
  rw [←len]
  apply count_points nd
  intro z m
  obtain ⟨hit,l,r⟩ := inside _ m
  exact ⟨hit,bad.le.trans (neg_le_neg_iff.mp r),(neg_lt_neg_iff.mp l).le⟩

theorem east {goal : ℝ} (walk : Marked true T H n (w.eval τ) (hi.eval τ))
    (range : ∃ v ∈ UpperChain T, goal ≤ v.1)
    (narrow : count outer (w.eval τ).1 goal < n) : goal ≤ (hi.eval τ).1 := by
  rcases walk.2 with last|⟨xs,len,ord,inside⟩
  · obtain ⟨v,m,lt⟩ := range
    exact lt.trans (last _ m)
  by_contra! bad
  have nd : xs.Nodup := ord.imp fun h e => h.ne (by rw [e])
  apply narrow.not_ge
  rw [←len]
  apply count_points nd
  intro z m
  obtain ⟨hit,l,r⟩ := inside _ m
  exact ⟨hit,l.le,r.trans bad.le⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
