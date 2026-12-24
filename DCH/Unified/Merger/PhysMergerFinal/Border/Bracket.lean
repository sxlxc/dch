module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Motion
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

structure Bracket (τ : Params) (T : Finset Point) (l r : Loc) (c : ℝ) : Prop where
  edge : Adjacent (upperVertices T) (l.eval τ) (r.eval τ)
  col : c ∈ Icc (l.eval τ).1 (r.eval τ).1

variable {c e : ℝ} {u' w' : Loc}

theorem Bracket.bound {d : BoundRec} {eq : EdgeEquality S T H} {high : Bool}
    (match_ : d.matches τ high (.equality eq)) :
    ∃ line ∈ d.line, Bracket τ T line.a line.b eq.point.1 := by
  obtain ⟨_,_,line,ml,adj,hit⟩ := match_
  exact ⟨_,ml,adj,DCH.Merger.Exterior.segment_column adj.2.2.1.le hit⟩

theorem Bracket.west (a : Bracket τ T u u' c) {v : Loc}
    (m : v.eval τ ∈ upperVertices T) (h : (u.eval τ).1 < (v.eval τ).1) : c ≤ (v.eval τ).1 :=
  a.col.2.trans (a.edge.2.2.2 _ m h)

theorem Bracket.east (a : Bracket τ T w' w e) {v : Loc}
    (m : v.eval τ ∈ upperVertices T) (h : (v.eval τ).1 < (w.eval τ).1) : (v.eval τ).1 ≤ e := by
  rcases le_or_gt (v.eval τ).1 (w'.eval τ).1 with le|gt
  · exact le.trans a.col.1
  exact (h.not_ge (a.edge.2.2.2 _ m gt)).elim

theorem count_sub {a b c d : ℝ} (L : List Point) (left : c ≤ a) (right : b ≤ d) :
    count L a b ≤ count L c d := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [DCH.Merger.closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc] at ih ⊢
    split_ifs <;> grind

theorem count_cut (L : List Point) (a b c : ℝ) :
    count L a c ≤ count L a b + count L b c := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [DCH.Merger.closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc] at ih ⊢
    split_ifs <;> grind

theorem bounded_middle (model : Model x sd τ T H) (surf : Ribbon.Surface x sd h τ T H)
    (l : Bracket τ T u u' c) (r : Bracket τ T w' w e)
    (mu : u ∈ x.lane sd) (mw : w ∈ x.lane sd) :
    (columns (x.lane sd) τ u w).length ≤ 6 + 2 * count outer c e := by
  have lane := surf.lane
  let all := columns (x.lane sd) τ u w
  let mid := all.filter (fun z => decide (z ≠ u ∧ z ≠ w))
  have ord := Forward.ordered lane u w
  have nd : all.Nodup := ord.imp fun h e => h.ne (by rw [e])
  have mn : (mid.map (Loc.eval τ)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (ord.filter _).imp fun h e => h.ne (congrArg Prod.fst e)
  have small : mid.length ≤ 2 * count outer c e + 4 := by
    rw [←List.length_map (f:=Loc.eval τ)]
    apply exposed_columns surf mn
    intro v m
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,neq⟩ := List.mem_filter.mp hz
    obtain ⟨ne,ne'⟩ := of_decide_eq_true neq
    obtain ⟨mz,clear,a,b⟩ := Forward.mem_columns.mp mem
    exact ⟨(surf.in_reps mz).mpr clear,l.west (model.vertex mz)
      (a.lt_of_ne fun eq => ne (Contact.lane_inj lane mz mu eq.symm)),
      r.east (model.vertex mz) (b.lt_of_ne fun eq => ne' (Contact.lane_inj lane mz mw eq))⟩
  have sub : all.toFinset ⊆ insert u (insert w mid.toFinset) := by
    intro v m
    simp [mid]
    grind [List.mem_toFinset]
  change all.length ≤ _
  rw [←List.toFinset_card_of_nodup nd]
  have := Finset.card_le_card sub
  have := Finset.card_insert_le u (insert w mid.toFinset)
  have := Finset.card_insert_le w mid.toFinset
  have := List.toFinset_card_le mid
  omega

end DCH.Unified.Merger.PhysMergerFinal.Border
