module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Walk
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Volume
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

open Forward (mem_columns crossed)
theorem exposed_columns (surf : Ribbon.Surface x sd h τ T H) {xs : List Point} {l r : ℝ}
    (nd : xs.Nodup)
    (sub : ∀ z ∈ xs, z ∈ ClippedChain (Ribbon.reps x sd τ) ∅ ∧ z.1 ∈ Icc l r) :
    xs.length ≤ 2 * count outer l r + 4 := by
  have small := count_points nd sub
  have openLe := Historical.open_le_closed outer l r
  have more := closed_open_columns (UpperChain (discretize (Ribbon.reps x sd τ) ∅))
    (upperChain_increasing _) l r
  have vol := surf.volume l r
  omega

theorem middle (surf : Ribbon.Surface x sd h τ T H) (lo hi : Loc) :
    (columns (x.lane sd) τ lo hi).length ≤
      2 * count outer (lo.eval τ).1 (hi.eval τ).1 + 4 := by
  have ord := (Forward.increasing surf.lane).filter (fun z => decide (Ribbon.Exposed (x.lane sd) z ∧
    (lo.eval τ).1 ≤ (z.eval τ).1 ∧ (z.eval τ).1 ≤ (hi.eval τ).1))
  have nd : ((columns (x.lane sd) τ lo hi).map (Loc.eval τ)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact ord.imp fun h e => h.ne (congrArg Prod.fst e)
  rw [←List.length_map (f:=Loc.eval τ)]
  apply exposed_columns surf nd
  intro z m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  obtain ⟨mv,c,range⟩ := mem_columns.mp hv
  exact ⟨(surf.in_reps mv).mpr c,range⟩

theorem span_size (surf : Ribbon.Surface x sd h τ T H)
    (inj : Forward.Unique (x.lane sd))
    (mu : u ∈ x.lane sd) (mw : w ∈ x.lane sd)
    (ml : lo ∈ x.lane sd) (mr : hi ∈ x.lane sd)
    (left : Walk h false n u lo) (right : Walk h true n w hi) (pos : 0 < n) :
    Ribbon.Exposed (x.lane sd) lo ∧ Ribbon.Exposed (x.lane sd) hi ∧
    (columns (x.lane sd) τ lo hi).length ≤
      3*n + 3*n + (columns (x.lane sd) τ u w).length := by
  obtain ⟨_,lc,l⟩ := Forward.walked surf inj mu rfl ml rfl left
  obtain ⟨_,rc,r⟩ := Forward.walked surf inj mw rfl mr rfl right
  refine ⟨lc pos,rc pos,?_⟩
  let L := crossed (x.lane sd) τ false u lo
  let R := crossed (x.lane sd) τ true w hi
  let C := columns (x.lane sd) τ u w
  have sub : (columns (x.lane sd) τ lo hi).toFinset ⊆ (L ∪ R) ∪ C.toFinset := by
    intro v m
    obtain ⟨mv,c,a,b⟩ := mem_columns.mp (List.mem_toFinset.mp m)
    simp only [Finset.mem_union,List.mem_toFinset]
    rcases lt_or_ge (v.eval τ).1 (u.eval τ).1 with before|notBefore
    · exact .inl (.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mv,c,
        neg_lt_neg before,neg_le_neg a⟩))
    rcases lt_or_ge (w.eval τ).1 (v.eval τ).1 with after|notAfter
    · exact .inl (.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mv,c,after,b⟩))
    exact .inr (mem_columns.mpr ⟨mv,c,notBefore,notAfter⟩)
  have nd : (columns (x.lane sd) τ lo hi).Nodup :=
    ((Forward.corridor surf inj lo hi).path.1).of_map _
  rw [←List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add l r))
      (List.toFinset_card_le C)))

theorem spanned (surf : Ribbon.Surface x sd h τ T H)
    (inj : Forward.Unique (x.lane sd))
    (mu : u ∈ x.lane sd) (mw : w ∈ x.lane sd)
    (ml : lo ∈ x.lane sd) (mr : hi ∈ x.lane sd)
    (left : Walk h false n u lo) (right : Walk h true n w hi) (pos : 0 < n) :
    Ribbon.Exposed (x.lane sd) lo ∧ Ribbon.Exposed (x.lane sd) hi ∧
    (columns (x.lane sd) τ lo hi).length ≤
      3*n + 3*n + (2 * count outer (u.eval τ).1 (w.eval τ).1 + 4) := by
  obtain ⟨lc,rc,lim⟩ := span_size surf inj mu mw ml mr left right pos
  exact ⟨lc,rc,lim.trans (Nat.add_le_add_left (middle surf u w) _)⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
