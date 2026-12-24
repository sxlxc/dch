module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekMembership
import Mathlib.Tactic

/-! A probe routed through a cut stops at the guard, or just beyond a live defining tip. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

private theorem order_cross {lo hi hit mark y : ℝ} {covered skip : Prop}
    (low : lo < hit) (high : hit < hi)
    (right : mark ≤ y → y ≤ hit → covered)
    (left : hit ≤ y → y ≤ mark → covered)
    (inside : lo < y → y < hi → covered)
    (end_ : y = hi → skip → covered)
    (bounds : covered → y ≤ hi ∧ (y = hi → skip)) :
    mark < y ∧ ¬covered ↔ hi ≤ y ∧ (skip → hi < y) := by
  constructor
  · rintro ⟨later,no⟩
    have hd := lt_of_not_ge (fun h => no (right later.le h))
    have after_ := le_of_not_gt (fun h => no (inside (low.trans hd) h))
    exact ⟨after_,fun same => after_.lt_of_ne (fun eq => no (end_ eq.symm same))⟩
  rintro ⟨after_,past⟩
  have no : ¬covered := by
    intro yes
    obtain ⟨le,eq⟩ := bounds yes
    exact le.not_gt (past (eq (le.antisymm after_)))
  exact ⟨lt_of_not_ge (fun h => no (left (high.le.trans after_) h)),no⟩

private theorem thru_iff
    (mw : w ∈ H) (at_ : m ∈ w.extent (upperClosure T))
    (apart : (↑H : Set Shortcut).PairwiseDisjoint (fun c => c.extent (upperClosure T))) (y : ℝ) :
    thru east T H m y ↔ column east m < column east y ∧ y ∉ w.extent (upperClosure T) := by
  refine and_congr_right (fun _ => ⟨fun h => h _ mw at_,fun miss u mu hit => ?_⟩)
  have eq : w = u := by
    by_contra bad
    exact Set.disjoint_left.mp (apart mw mu bad) at_ hit
  exact eq ▸ miss

theorem ProbeFacts.equal (a : ProbeFacts x A τ d) (mu : l ∈ x.lane d) (mv : v ∈ x.lane d)
    (eq : (l.eval τ).1 = (v.eval τ).1) : l = v := by
  have nd : ((x.lane d).map (fun u => (u.eval τ).1)).Nodup :=
    List.pairwise_map.mpr (a.ordered.imp fun lt => lt.ne)
  exact List.inj_on_of_nodup_map nd mu mv eq

def facingGuard (east : Bool) (l r : Loc) := if east then r else l

theorem beyond (a : ProbeFacts x A τ d) (mc : c ∈ x.cuts d)
    (br : Bracket (x.lane d) c l r) (mv : v ∈ x.lane d)
    (eq : w = ⟨c.left.eval τ,c.right.eval τ,(a.cert.directions d).valid c mc⟩)
    (at_ : m ∈ w.extent (upperClosure (A.side d).toFinset)) (east : Bool) :
    let y := column east (v.eval τ).1
    let target := facingGuard east l r
    let border := column east (target.eval τ).1
    thru east (A.side d).toFinset (x.family τ d) m (v.eval τ).1 ↔
      border ≤ y ∧ (target.point = (tip east c).point → border < y) := by
  have eval : c.symbolic.evalOption τ = some w := by
    rw [eq]
    exact SymShortcut.evalOption_eq_some rfl rfl
  have mw : w ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,eval⟩)
  have run := a.runs _ mc l r br
  obtain ⟨u,mu,own⟩ := br.nonempty
  obtain ⟨lo,hi⟩ := (run u mu).mp own
  have touch := (a.membership mc mu eq).mpr (.inl own)
  have pos := a.membership mc mv eq
  rw [run v mv] at pos
  have lb (same : v.point = c.left.point) : l = v ∧ l.point = c.left.point := by
    have hit := br.leftTip (List.mem_map.mpr ⟨_,mv,same⟩)
    exact ⟨a.equal br.left mv (congrArg (fun p : TaggedPoint => (p.eval τ).1) (hit.trans same.symm)),hit⟩
  have rb (same : v.point = c.right.point) : r = v ∧ r.point = c.right.point := by
    have hit := br.rightTip (List.mem_map.mpr ⟨_,mv,same⟩)
    exact ⟨a.equal br.right mv (congrArg (fun p : TaggedPoint => (p.eval τ).1) (hit.trans same.symm)),hit⟩
  have cx := extent_ord (T:=(A.side d).toFinset) w

  dsimp only
  rw [thru_iff mw at_ (a.cert.directions d).apart]
  cases east
  · simp only [facingGuard,tip,column,Bool.false_eq_true,ite_false]
    refine order_cross (neg_lt_neg hi) (neg_lt_neg lo)
      (fun h k => cx.out touch at_ ⟨neg_le_neg_iff.mp k,neg_le_neg_iff.mp h⟩)
      (fun h k => cx.out at_ touch ⟨neg_le_neg_iff.mp k,neg_le_neg_iff.mp h⟩)
      (fun h k => pos.mpr (.inl ⟨neg_lt_neg_iff.mp k,neg_lt_neg_iff.mp h⟩)) ?_ ?_
    · intro same skip
      have e := a.equal mv br.left (neg_inj.mp same)
      exact pos.mpr (.inr (.inl (e.symm ▸ skip)))
    intro mem
    rcases pos.mp mem with pair|left|right
    · exact ⟨neg_le_neg pair.1.le,fun eq => ((neg_lt_neg pair.1).ne eq).elim⟩
    · exact ⟨by rw [(lb left).1],fun _ => (lb left).2⟩
    have lt := lo.trans hi
    rw [(rb right).1] at lt
    exact ⟨neg_le_neg lt.le,fun eq => ((neg_lt_neg lt).ne eq).elim⟩
  simp only [facingGuard,tip,column,ite_true]
  refine order_cross lo hi (fun h k => cx.out at_ touch ⟨h,k⟩)
    (fun h k => cx.out touch at_ ⟨h,k⟩)
    (fun h k => pos.mpr (.inl ⟨h,k⟩)) ?_ ?_
  · intro same skip
    have e := a.equal mv br.right same
    exact pos.mpr (.inr (.inr (e.symm ▸ skip)))
  intro mem
  rcases pos.mp mem with pair|left|right
  · exact ⟨pair.2.le,fun eq => (pair.2.ne eq).elim⟩
  · have lt := lo.trans hi
    rw [(lb left).1] at lt
    exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  exact ⟨by rw [(rb right).1],fun _ => (rb right).2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
