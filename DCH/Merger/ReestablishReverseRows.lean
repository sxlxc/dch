module

public import DCH.Merger.ReestablishReverseFrame
import Mathlib.Tactic

/-! The interval offsets on an untouched source wing are unchanged on the
left and shift by the edit length on the right. This remains true for an
empty slice between two equality endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {v : SpliceView} {l r : Point} {d : Bool}

private theorem count_initial (A : List Point) (test : Point→Bool) (n : ℕ) (hn : n≤A.length)
    (eq : ∀ i (h : i<A.length), test A[i]=true ↔ i<n) : A.countP test=n := by
  induction A generalizing n with
  | nil => simp only [List.length_nil,Nat.le_zero] at hn; simp [hn]
  | cons z A ih =>
    cases n with
    | zero =>
      apply List.countP_eq_zero.mpr
      intro p m
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
      exact fun h' => Nat.not_lt_zero i ((eq i h).mp h')
    | succ n =>
      have yes := (eq 0 (by simp)).mpr (Nat.zero_lt_succ _)
      change test z=true at yes
      have tail := ih n (by simpa using hn) (fun i h => by
        have v := eq i.succ (by simpa using h)
        change (test A[i]=true ↔ i.succ<n.succ) at v
        simpa only [Nat.succ_lt_succ_iff] using v)
      simp [yes,tail]

theorem first_columns {p q : Point} {t : CandidateTable S} {s : Slice (SiteInput S)} (f : CandidateFrame t p q s)
    (rows : SliceRows p q s) (w : p.1≤q.1) : (UpperChain S).countP (fun z => decide (z.1<p.1))=s.first := by
  have lim : s.past≤(UpperChain S).length := t.size ▸ f.backing ▸ s.bound
  apply count_initial _ _ _ (s.order.trans lim)
  intro i hi
  simp only [decide_eq_true_eq]
  constructor
  · intro low
    by_contra! past
    rcases lt_or_ge i s.past with inside|after
    · exact low.not_ge (f.between rows i past inside).choose_spec.1
    · exact low.not_ge (w.trans (f.later i hi after).le)
  · exact f.earlier i hi

namespace ReverseWing
variable (w : ReverseWing v V T l r d)
include w

theorem bounds_old : l.1<v.old.1 ∧ v.old.1<r.1 := ⟨(w.edit.old_left_link w.left).2.2.1,(w.edit.old_right_link w.right).2.2.1⟩
theorem bounds_fresh {z : Point} (m : z∈v.fresh) : l.1<z.1 ∧ z.1<r.1 :=
  ⟨(w.edit.fresh_column z m).1 l w.left,(w.edit.fresh_column z m).2 r w.right⟩

def OnWing (x : ℝ) := if d then r.1≤x else x≤l.1

omit w in
theorem Before.onWing {x : ℝ} (h : Before (d:=d) (l:=l) (r:=r) x) : OnWing (d:=d) (l:=l) (r:=r) x := by cases d <;> exact h.le

theorem closed_part (p q : Point) (hp : OnWing (l:=l) (r:=r) (d:=d) p.1) (hq : OnWing (l:=l) (r:=r) (d:=d) q.1) :
    closedPart (UpperChain T) p.1 q.1=closedPart (UpperChain V) p.1 q.1 := by
  have absent (z : Point) (le : l.1<z.1) (ge : z.1<r.1) : z.1∉Icc p.1 q.1 := by
    cases d <;> simp only [OnWing,Bool.false_eq_true,↓reduceIte] at hp hq
    · exact fun h => le.not_ge (h.2.trans hq)
    · exact fun h => ge.not_ge (hp.trans h.1)
  have old := absent _ w.bounds_old.1 w.bounds_old.2
  have fresh : v.fresh.filter (fun z => decide (z.1∈Icc p.1 q.1))=[] := List.filter_eq_nil_iff.mpr
    (fun z m => by simp [absent z (w.bounds_fresh m).1 (w.bounds_fresh m).2])
  simp only [closedPart,←w.edit.after.canonical,←w.edit.before.canonical,SpliceView.newList,SpliceView.oldList,List.filter_append,List.filter_singleton,old,decide_false,Bool.cond_false,fresh,List.append_nil]

theorem closed_offset (p : Point) (hp : OnWing (l:=l) (r:=r) (d:=d) p.1) :
    let old := (UpperChain V).countP (fun z => decide (z.1<p.1))
    (UpperChain T).countP (fun z => decide (z.1<p.1))=if d then old+v.fresh.length-1 else old := by
  cases d
  · change p.1≤l.1 at hp
    have old := (hp.trans_lt w.bounds_old.1).not_gt
    have fresh : v.fresh.countP (fun z => decide (z.1<p.1))=0 := List.countP_eq_zero.mpr (fun z m => by simp [(hp.trans_lt (w.bounds_fresh m).1).not_gt])
    simp [←w.edit.after.canonical,←w.edit.before.canonical,SpliceView.newList,SpliceView.oldList,List.countP_append,old,fresh]
  · change r.1≤p.1 at hp
    have old := w.bounds_old.2.trans_le hp
    have fresh : v.fresh.countP (fun z : Point => decide (z.1<p.1))=v.fresh.length := List.countP_eq_length.mpr (fun z m => decide_eq_true ((w.bounds_fresh m).2.trans_le hp))
    simp only [←w.edit.after.canonical,←w.edit.before.canonical,SpliceView.newList,SpliceView.oldList,List.countP_append,List.countP_singleton,old,decide_true,↓reduceIte,fresh]
    omega

/-- Rebase the saved descriptor by changing only its backing store and
its offsets. -/
def rebase (newTable : CandidateTable T) (s : Slice (SiteInput V)) : Slice (SiteInput T) :=
  newTable.joinSlice (if d then s.first+v.fresh.length-1 else s.first) s.size

theorem rebase_closed {p q : Point} {prior : CandidateTable V} (s : Slice (SiteInput V)) (rows : SliceRows p q s) (frame : CandidateFrame prior p q s)
    (hp : OnWing (l:=l) (r:=r) (d:=d) p.1) (hq : OnWing (l:=l) (r:=r) (d:=d) q.1) (width : p.1≤q.1) (newTable : CandidateTable T) :
    let next := rebase (d:=d) (v:=v) newTable s
    SliceRows p q next ∧ CandidateFrame newTable p q next ∧ next.items.map SiteInput.p=s.items.map SiteInput.p ∧ next.size=s.size := by
  let arr := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  have valid (x : ℝ) : arr.Valid x := ColumnArray.valid_build _ _
  let full := (newTable.interval arr p q).handle
  have out : SliceRows p q full := newTable.interval_correct arr p q width (valid _) (valid _)
  have f : CandidateFrame newTable p q full := CandidateFrame.start newTable arr p q width (valid _) (valid _)
  have keys := out.points.trans ((w.closed_part p q hp hq).trans rows.points.symm)
  have size := congrArg List.length keys
  simp only [List.length_map,Slice.length_items] at size
  have init := w.closed_offset p hp
  simp only [first_columns f out width,first_columns frame rows width] at init
  have desc : rebase (d:=d) (v:=v) newTable s=full := CandidateTable.slice_at f _ _ init.symm size.symm
  exact desc ▸ ⟨out,f,keys,size⟩

theorem rebase_spec {p q : Point} {prior : CandidateTable V} (s : Slice (SiteInput V)) (rows : SliceRows p q s) (frame : CandidateFrame prior p q s)
    (hp : Before (l:=l) (r:=r) (d:=d) p.1) (hq : Before (l:=l) (r:=r) (d:=d) q.1) (width : p.1≤q.1) (newTable : CandidateTable T) :
    let next := rebase (d:=d) (v:=v) newTable s
    SliceRows p q next ∧ CandidateFrame newTable p q next ∧ next.items.map SiteInput.p=s.items.map SiteInput.p ∧ next.size=s.size := w.rebase_closed s rows frame hp.onWing hq.onWing width newTable

end ReverseWing
end DCH.Merger.Historical
