module

public import DCH.Merger.SearchSpineEnds
import Mathlib.Tactic

/-! One incident payload gives the end column for a one-cell streak
or a witness vertex proving that the first edge has already ended. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

def edgeLimit (g : Store) (dir : Bool) (at_ : Ref) : TimeM ℕ (Option ℝ) := do
  TimeM.tick 9
  let some cell := g.payload (if dir then at_ else g.prev at_) | return none
  let tag := if dir then cell.2.2.2.2 else cell.2.2.2.1
  return if tag.crossing then some tag.left else none

theorem edgeLimit_time (g : Store) (dir : Bool) (at_ : Ref) :
    (edgeLimit g dir at_).time=9 := by
  unfold edgeLimit
  simp only [TimeM.time_bind,TimeM.time_tick]
  split <;> rfl

theorem Piece.forward (one : Piece xs p q) (line : Line a b xs) (good : Valid g xs) :
    (edgeLimit g true (atGuard b p.point)).ret=
      if (signal q).crossing then some (signal q).left else none := by
  obtain ⟨x,m,l,_,_,tag⟩ := one
  rw [←l,line.ref_eq m]
  simp only [edgeLimit,TimeM.ret_bind,↓reduceIte,(good.live _ x).mpr ⟨m,rfl⟩,tag,TimeM.ret_pure]

theorem Piece.backward (one : Piece xs p q) (line : Line a b xs) (good : Valid g xs) :
    (edgeLimit g false (atGuard b q.point)).ret=
      if (signal p).crossing then some (signal p).left else none := by
  obtain ⟨x,m,_,r,tag,_⟩ := one
  have back := (next_guard good.chain line m).2
  rw [line.ref_eq m] at back
  rw [←r]
  simp only [edgeLimit,TimeM.ret_bind,Bool.false_eq_true,↓reduceIte,back,(good.live _ x).mpr ⟨m,rfl⟩,
    tag,TimeM.ret_pure]

def Limit (T : Finset Point) (l r final : ℝ) (hit : Option ℝ) :=
  hit=some final ∨ hit=none ∧ ∃z∈upperVertices T,z.1∈Ioo l r

theorem limits (line : Line a b xs) (good : Valid g xs)
    (geo : Exchange.Geometry S T H K) (low : α.point=e.point) (high : β.point=f.point)
    (wide : e.point.1<f.point.1) (neg : Ioo e.point.1 f.point.1 ⊆ reverseZone S T H)
    (s : HeldSites tab (.equality α) (.equality β)) (sub : (tokens s).map ready⊆xs) :
    Limit T e.point.1 f.point.1 f.point.1 (edgeLimit g true (atGuard b e.point)).ret ∧
    Limit T e.point.1 f.point.1 e.point.1 (edgeLimit g false (atGuard b f.point)).ret := by
  have width : (SiteEnd.equality α).point.1<(SiteEnd.equality β).point.1 := by
    change α.point.1<β.point.1
    rwa [low,high]
  constructor
  · obtain ⟨u,cell,where_⟩ := first_piece s width
    have read_ := (cell.lift sub).forward line good
    rw [←low,show α.point=(SiteEnd.equality α).point from rfl,read_]
    rcases where_ with rfl|inside_
    · left; simp only [signal,high,↓reduceIte]
    · have sel := interior_selected (p:=u) geo low high neg inside_
      right
      rw [sel.1]
      change u.point.1∈Ioo α.point.1 β.point.1 at inside_
      rw [high] at inside_
      exact ⟨rfl,_,sel.2,inside_⟩
  · obtain ⟨u,cell,where_⟩ := last_piece s width
    have read_ := (cell.lift sub).backward line good
    rw [←high,show β.point=(SiteEnd.equality β).point from rfl,read_]
    rcases where_ with rfl|inside_
    · left; simp only [signal,low,↓reduceIte]
    · have sel := interior_selected (p:=u) geo low high neg inside_
      right
      rw [sel.1]
      change u.point.1∈Ioo α.point.1 β.point.1 at inside_
      rw [low] at inside_
      exact ⟨rfl,_,sel.2,inside_⟩

end Spine
end DCH.Merger.ReversePatch
