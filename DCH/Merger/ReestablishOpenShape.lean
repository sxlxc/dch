module

public import DCH.Merger.ReestablishFusedMargins
public import DCH.Merger.OpenPhaseTwo
import Mathlib.Tactic

/-! Identify the first and last open bands of the first-phase output.
Closing an open cut against its saved neighboring streak preserves every
complete band in the interior. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SiteBand
open Set Overlay
variable {S T U : Finset Point} {G : Finset Shortcut}
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G

theorem Tiling.first_of_column {a b : ℝ} {F : List B} (h : Tiling U a b F) {u : B} (hit : u∈F) (at_ : u.lo=a) : ∃ rest, F=u::rest := by
  cases h with
  | nil => cases hit
  | cons first _ width tail =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨_,rfl⟩
    · exact (width.not_ge ((tail.restrictions _ later).2.1.trans_eq at_)).elim

theorem Tiling.last_of_column {a b : ℝ} {F : List B} (h : Tiling U a b F) {u : B} (hit : u∈F) (at_ : u.hi=b) : ∃ rest, F=rest++[u] := by
  induction h with
  | nil => cases hit
  | @cons first high tail _ width next ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · have clear : tail=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z mem => by
        obtain ⟨_,lo,w,hi⟩ := next.restrictions _ mem
        exact w.not_ge (hi.trans (at_ ▸ lo)))
      exact ⟨[],by simp [clear]⟩
    · obtain ⟨tail,repr⟩ := ih later at_
      exact ⟨first::tail,by simp [repr]⟩

private theorem normalize_normal {F : List B} {lo hi : ℝ} (clean : Fused U lo hi F) {u : B} (m : u∈F) : u.normalize=u := by
  cases u with
  | reversed => rfl
  | ordinary b => cases b with | normal => rfl | inverted e f => exact (clean.ordinary _ m e f rfl).elim

private theorem feed_ends {front tail : List B} (ok : ∀ u∈front, u.normalize=u ∧ u.rightCut=false) :
    front.foldr (fun b => put b.normalize) tail=front++tail := by
  induction front with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨norm,closed⟩ := ok b List.mem_cons_self
    rw [List.foldr_cons,norm,ih (fun u hit => ok u (List.mem_cons_of_mem _ hit))]
    change put b (bs++tail)=b::(bs++tail)
    cases b with
    | ordinary => rfl
    | reversed p q => cases q with | equality => rfl | cut => cases closed

theorem Fused.precedes_last {F : List B} {lo hi : ℝ} (clean : Fused U lo hi F) {front : List B} {u : B} (eq : F=front++[u]) :
    ∀ z∈front, z.normalize=z ∧ z.rightCut=false := by
  subst F
  intro z mz
  have m := List.mem_append_left [u] mz
  refine ⟨normalize_normal clean m,?_⟩
  by_contra! no
  have last := clean.tiling.last_of_column m ((clean.ends z m).2 (by simpa using no))
  obtain ⟨xs,h⟩ := last
  have same := congrArg List.getLast? h
  have zu : u=z := by simpa using same
  have ordered : ∀ (ll rr : ℝ) (F : List B), Tiling U ll rr F → F.Pairwise (fun p q => p.lo<q.lo) := by
    intro ll rr src t
    induction t with
    | nil => exact .nil
    | cons first sound w next ih => exact .cons (fun j jm => w.trans_le (next.restrictions _ jm).2.1) ih
  have pre := (List.pairwise_append.mp (ordered _ _ _ clean.tiling)).2.2 z mz u List.mem_cons_self
  exact pre.ne (congrArg SiteBand.lo zu.symm)

theorem Fused.left_open_shape {F : List B} {lo hi x : ℝ} {f : E} (s : Fused U lo hi F) (m : .reversed (.cut x) (.equality f)∈F) :
    ∃ tail, F=.reversed (.cut x) (.equality f)::tail := s.tiling.first_of_column m ((s.ends _ m).1 rfl)

theorem Fused.right_open_shape {F : List B} {lo hi y : ℝ} {f : E} (s : Fused U lo hi F) (m : .reversed (.equality f) (.cut y)∈F) :
    ∃ front, F=front++[.reversed (.equality f) (.cut y)] := s.tiling.last_of_column m ((s.ends _ m).2 rfl)

theorem fuse_left_open (src : List B) (x : ℝ) (i f : E) {tail : List B} (shape : fuse src=.reversed (.cut x) (.equality f)::tail) :
    fuse ([.reversed (.equality i) (.cut x)]++src)=.reversed (.equality i) (.equality f)::tail := by
  change put (.reversed (.equality i) (.cut x)) (fuse src)=_
  rw [shape]; rfl

theorem fuse_right_open (src : List B) {lo hi y : ℝ} (clean : Fused U lo hi (fuse src)) (f i : E) {front : List B}
    (shape : fuse src=front++[.reversed (.equality f) (.cut y)]) :
    fuse (src++[.reversed (.cut y) (.equality i)])=front++[.reversed (.equality f) (.equality i)] := by
  have agree := fuse_middle [] src [SiteBand.reversed (.cut y) (.equality i)]
  simp only [List.nil_append] at agree
  rw [←agree,shape,List.append_assoc]
  change (front++_).foldr (fun b => put b.normalize) []=_
  rw [List.foldr_append,feed_ends (clean.precedes_last shape)]
  rfl

theorem Fused.append_after_closed {src : List B} {lo hi : ℝ} (s : Fused U lo hi (fuse src))
    (closed : ∀ z∈fuse src, z.rightCut=false) (last : List B) : fuse (src++last)=fuse src++fuse last := by
  have only := fuse_middle [] src last
  simp only [List.nil_append] at only
  rw [←only,fuse,List.foldr_append]
  exact feed_ends (fun z m => ⟨normalize_normal s m,closed z m⟩)

end DCH.Merger.SiteBand
