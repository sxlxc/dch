module

public import DCH.Merger.TwoPhase
import Mathlib.Tactic

/-! Phase II when a replace joins two previously separate streaks. The old
left and right open splitters are retained. Only the intervening inputs are
fresh. The two old equality points separate every relevant old extent, so
the geometric tests satisfy the special joined splitter's color history. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical

variable {S S' T : Finset Point} {H : Finset Shortcut}
local notation "Old" => PointCertificate S T H
local notation "New" => PointCertificate S' T H

theorem inner_replace_extents (a : Old) (b : New) (same : a.origin=b.origin) (shrunk : upperClosure S' ⊆ upperClosure S) :
    a.left.1 ≤ b.left.1 ∧ b.right.1 ≤ a.right.1 := by
  have contain : b.interval ⊆ a.interval := by
    rw [←a.extent_eq,←b.extent_eq]
    obtain ⟨p,ray,pi,l,r,lv,rv,le,re⟩ := a
    obtain ⟨q,ray',qi,l',r',lv',rv',le',re'⟩ := b
    change p=q at same
    subst q
    exact extentAfterReplaceSubset ray ray' H shrunk Subset.rfl
  have w := b.origin_mem.1.trans b.origin_mem.2
  exact ⟨(contain (show b.left.1 ∈ b.interval from ⟨le_rfl,w⟩)).1,
    (contain (show b.right.1 ∈ b.interval from ⟨w,le_rfl⟩)).2⟩

theorem separated_by_contacts (p q : Old) (e f : EdgeEquality S T H) (prior : p.origin.1 < e.point.1)
    (gap : e.point.1 < f.point.1) (after : f.point.1 < q.origin.1) :
    p.right.1 < q.left.1 :=
  ((SiteEnd.selected p).exits_ordered (.equality e) ⟨prior,trivial⟩).trans_lt
    (gap.trans_le ((SiteEnd.equality f).exits_ordered (.selected q) ⟨after,trivial⟩))

/-- The special closed join starts with the right block unavailable to red
and the left block unavailable to blue. No color restriction applies to
the intervening newly supplied list. -/
theorem join_history {read : ℝ → SiteInput S'} (p q : New) (L R : Open ℝ) (fresh : List ℝ)
    (c : ProtectedColoring (L.items++fresh++R.items).length)
    (colors : SiteBits read p q (L.items++fresh++R.items) c)
    (nonblue : ∀ x ∈ L.items, ¬leftShadowTest (read x).ray q.left)
    (nonred : ∀ x ∈ R.items, ¬rightShadowTest (read x).ray p.right) :
    (TreeSplitter.join L R fresh).colors.Shrinks c := by
  change c.redEnd.val ≤ L.ends.size+fresh.length ∧ L.ends.size ≤ c.beforeBlue.val
  have hl : L.ends.size=L.items.length := L.ends.size_ok
  rw [hl]
  let xs := L.items++fresh++R.items
  have bits (i : ℕ) (h : i<xs.length) :
      (i+1 ≤ c.redEnd.val ↔ rightShadowTest (read xs[i]).ray p.right) ∧
      (c.beforeBlue.val < i+1 ↔ leftShadowTest (read xs[i]).ray q.left) := by
    obtain ⟨r,b⟩ := Prod.mk.inj (show (_,_) = (_,_) from colors i h)
    exact ⟨decide_eq_decide.mp r,decide_eq_decide.mp b⟩
  constructor
  · by_contra! bad
    let i := L.items.length+fresh.length
    have n := c.redEnd.isLt
    have bound : i<xs.length := by simp only [xs,List.length_append] at n ⊢; dsimp [i]; omega
    have mem : xs[i] ∈ R.items := by
      have after : (L.items++fresh).length ≤ i := by simp [i]
      change ((L.items++fresh)++R.items)[i] ∈ R.items
      rw [List.getElem_append_right after]
      exact List.getElem_mem _
    exact nonred _ mem ((bits i bound).1.mp bad)
  · by_contra! bad
    let i := c.beforeBlue.val
    have bound : i<xs.length := by simp [xs]; omega
    have mem : xs[i] ∈ L.items := by
      have h : i < (L.items++fresh).length := by simp [i]; omega
      change ((L.items++fresh)++R.items)[i] ∈ L.items
      rw [List.getElem_append_left h,List.getElem_append_left bad]
      exact List.getElem_mem _
    exact nonblue _ mem ((bits i bound).2.mp (Nat.lt_succ_self _))

/-- The joined site performs an actual special closed query, including
its fresh-input transfer procedure, and finishes with a chain of tangent
certificates. The left and right retention hypotheses describe the actual
open records inherited across the splice. -/
theorem join_streak {read : ℝ → SiteInput S'} (oldP oldQ : Old) (p q : New) (sameP : oldP.origin=p.origin)
    (sameQ : oldQ.origin=q.origin) (e f : EdgeEquality S T H)
    (leftGuard : oldP.origin.1 < e.point.1) (between : e.point.1 < f.point.1) (rightGuard : f.point.1 < oldQ.origin.1)
    (L R : Open ℝ) (fresh : List ℝ) (rows : SiteRows read p.origin q.origin (L.items++fresh++R.items))
    (oldLeft : ∀ x ∈ L.items, (read x).p ∈ upperVertices S ∧ (read x).p.1 < e.point.1)
    (oldRight : ∀ x ∈ R.items, (read x).p ∈ upperVertices S ∧ f.point.1 < (read x).p.1)
    (shrunk : upperClosure S' ⊆ upperClosure S)
    (inside : ∀ x ∈ L.items++fresh++R.items, (read x).p ∈ interior (clippedRegion (upperClosure T) H)) :
    ∃ added calls, Refines read p q (L.items++fresh++R.items) (TreeSplitter.join L R fresh) added calls ∧
      calls=2*added.length+1 ∧ (p::(added++[q])).IsChain (fun a b => a.right.1 < b.left.1 ∧ Nonempty (TangentGap a b)) := by
  have pShrinks := inner_replace_extents oldP p sameP shrunk
  have qShrinks := inner_replace_extents oldQ q sameQ shrunk
  have sep := pShrinks.2.trans_lt ((separated_by_contacts oldP oldQ e f leftGuard between rightGuard).trans_le qShrinks.1)
  obtain ⟨colors,bits⟩ := rows.coloring p q
  apply (show (TreeSplitter.join L R fresh).colors.Shrinks colors → _ from fun h => by
    obtain ⟨a,n,run⟩ := refineInterior p q _ _ rows sep inside colors bits h
    exact ⟨a,n,run,run.certificate sep⟩)
  apply join_history p q L R fresh colors bits
  · intro x hx blue
    have pre := oldLeft x hx
    have v := inside x (List.mem_append_left _ (List.mem_append_left _ hx))
    obtain ⟨old,orig⟩ := PointCertificate.exists_at pre.1 v
    obtain ⟨now,origin⟩ := PointCertificate.exists_at (read x).ray.vertex v
    have shrink := inner_replace_extents old now (orig.trans origin.symm) shrunk
    have far := separated_by_contacts old oldQ e f (orig ▸ pre.2) between rightGuard
    have test : leftShadowTest now.rays q.left := by
      simpa only [leftShadowTest,(now.rays.directions_congr (read x).ray origin).2,origin] using blue
    exact (shrink.2.trans_lt (far.trans_le qShrinks.1)).not_ge ((leftTest_iff now q).mp test)
  · intro x hx red
    have pre := oldRight x hx
    have v := inside x (List.mem_append_right _ hx)
    obtain ⟨old,orig⟩ := PointCertificate.exists_at pre.1 v
    obtain ⟨now,origin⟩ := PointCertificate.exists_at (read x).ray.vertex v
    have shrink := inner_replace_extents old now (orig.trans origin.symm) shrunk
    have far := separated_by_contacts oldP old e f leftGuard between (orig ▸ pre.2)
    have test : rightShadowTest now.rays p.right := by
      simpa only [rightShadowTest,(now.rays.directions_congr (read x).ray origin).1,origin] using red
    exact (pShrinks.2.trans_lt (far.trans_le shrink.1)).not_ge ((rightTest_iff p now).mp test)

end DCH.Merger
