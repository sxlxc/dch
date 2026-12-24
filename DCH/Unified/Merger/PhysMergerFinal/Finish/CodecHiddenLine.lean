module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBoundaries
public import DCH.Unified.Merger.DisjointCoreCreate.HitCount
import Mathlib.Tactic

/-! A selected exit cannot lie on the extension of a fully hidden outer edge. -/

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


theorem segment_of_contact {p v w : Point} (a : Adjacent (upperVertices T) v w)
    (mem : p ∈ upperClosure T) (eq : p.2 = edgeHeight v w p.1) : p ∈ segment ℝ v w := by
  have lt := a.2.2.1
  have range : p.1 ∈ Icc v.1 w.1 := by
    constructor
    · by_contra! bad
      have less := upperVertex_strictly_above_chord a.1 mem a.2.1.1 bad lt
      apply less.ne
      rw [edgeHeight,edgeSlope,eq,edgeHeight,edgeSlope]
      field_simp [(sub_pos.mpr (bad.trans lt)).ne', (sub_pos.mpr lt).ne']
      ring
    by_contra! bad
    have less := upperVertex_strictly_above_chord a.2.1 a.1.1 mem lt bad
    apply less.ne
    rw [edgeHeight,edgeSlope,eq,edgeHeight,edgeSlope]
    field_simp [(sub_pos.mpr (lt.trans bad)).ne', (sub_pos.mpr lt).ne']
    ring
  have along := chord_graph lt range
  rw [←eq] at along
  exact along

theorem no_hidden_contact {e : BoundRec} {H : Finset Shortcut} {line : Line}
    {east : Bool} {q : SiteEnd S T H} {k : Shortcut}
    (high : k.height (l.eval τ).1 < (l.eval τ).2)
    (higher : k.height (r.eval τ).1 < (r.eval τ).2)
    (mk : k ∈ H) (adj : Adjacent (upperVertices T) (l.eval τ) (r.eval τ))
    (match_ : e.matches τ east q) (est : e.kind = .established) (ml : line ∈ e.line)
    (left : l ∈ line.hitA) (right : r ∈ line.hitB) : False := by
  cases q with
  | equality _ => exact nomatch est.symm.trans match_.1
  | selected c =>
    let p := if east then c.left else c.right
    have mem : p ∈ clippedRegion (upperClosure T) H := by
      have closed : IsClosed (clippedRegion (upperClosure T) H) :=
        (isClosed_upperClosure _).inter
          (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
      rw [←closed.closure_eq]
      unfold p
      cases east
      · exact c.rightExit.1
      exact c.leftExit.1
    obtain ⟨_,_,line',m,_,_,q,link,meet⟩ := match_
    obtain rfl := Option.some.inj (m.symm.trans ml)
    obtain rfl := Option.some.inj (link.symm.trans left)
    change line'.hitB = some r at right
    rw [right] at meet
    have height : p.2 = edgeHeight (q.eval τ) (r.eval τ) p.1 := by
      unfold p
      rw [←meet.2]
      exact Capacity.second_height adj.2.2.1 meet.1
    obtain ⟨raw,hidden⟩ := mem_clippedRegion.mp mem
    exact (segment_high high higher (segment_of_contact adj raw height)).not_ge (hidden _ mk)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
