module

public import DCH.Merger.ReestablishPadding
import Mathlib.Tactic

/-! Fuse the original phase-I stream or its already fused fragment into
the same extended streak. A band cut on both sides fills the slab. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SiteBand
open Set Overlay
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "B" => SiteBand S T H
local notation "E" => EdgeEquality S T H

private def feed (src tail : List B) := src.foldr (fun b => put b.normalize) tail

private theorem feed_put (b : B) (src tail : List B) : feed (put b.normalize src) tail=put b.normalize (feed src tail) := by
  cases src with
  | nil => cases b with
           | ordinary i => cases i <;> rfl
           | reversed a c => cases c <;> rfl
  | cons c xs =>
    have fold (z : B) (ys : List B) : feed (z::ys) tail=put z.normalize (feed ys tail) := rfl
    cases b with
    | ordinary i => cases i <;> rfl
    | reversed p q =>
      cases q with
      | equality => rfl
      | cut x =>
        cases c with
        | ordinary i => cases i <;> rfl
        | reversed a z =>
          cases a <;> cases z <;> simp only [normalize,put,fold]
          all_goals generalize feed xs tail=rest
          all_goals cases rest with
          | nil => rfl
          | cons head after => cases head with | ordinary _ => rfl | reversed v w => cases v <;> rfl

private theorem feed_fused (src tail : List B) : feed (fuse src) tail=feed src tail := by
  induction src with
  | nil => rfl
  | cons a src ih => exact (feed_put a (fuse src) tail).trans (congrArg (put a.normalize) ih)

theorem fuse_middle (pre src post : List B) : fuse (pre++fuse src++post)=fuse (pre++src++post) := by
  simp only [fuse,List.foldr_append]
  apply congrArg (fun tail => pre.foldr (fun b => put b.normalize) tail)
  exact feed_fused src (fuse post)

theorem fuse_joined {src : List B} {x y : ℝ} (left right : E) (all : fuse src=[.reversed (.cut x) (.cut y)]) :
    fuse ([.reversed (.equality left) (.cut x)]++src++[.reversed (.cut y) (.equality right)])=[.reversed (.equality left) (.equality right)] := by
  rw [←fuse_middle,all]; rfl

theorem Fused.only_join {src : List B} {a b x y : ℝ} (clean : Fused U a b src) (member : .reversed (.cut x) (.cut y)∈src) :
    x=a ∧ y=b ∧ src=[.reversed (.cut x) (.cut y)] := by
  have low : x=a := (clean.ends _ member).1 rfl
  have high : y=b := (clean.ends _ member).2 rfl
  refine ⟨low,high,?_⟩
  obtain rfl := low
  obtain rfl := high
  have full (u v : ℝ) (F : List B) (tile : Tiling U u v F) (i : B) (mem : i∈F) (lo : i.lo=u) (hi : i.hi=v) : F=[i] := by
    cases tile with
    | nil => cases mem
    | @cons b r bs sound width tail =>
      rcases List.mem_cons.mp mem with rfl|inTail
      · apply congrArg (i::·)
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j found
        have h := tail.restrictions j found
        exact h.2.2.1.not_ge (h.2.2.2.trans (hi ▸ h.2.1))
      · have h := tail.restrictions i inTail
        exact (width.not_ge (h.2.1.trans_eq lo)).elim
  exact full _ _ _ clean.tiling _ member rfl rfl

end DCH.Merger.SiteBand
