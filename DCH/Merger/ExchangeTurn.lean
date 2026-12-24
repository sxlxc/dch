module

public import DCH.Merger.ExchangePrepend
public import DCH.Merger.ExchangeSelections
import Mathlib.Tactic

/-! One pair of represented certificate streams suffices for both sides
between equality boundaries. Swapping views reuses both ordered streams
and never increases their joint reserve. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

private theorem turn_from {a b : P} {e f : X} {x y : Y}
    (g : Geometry S T G K) (s : Sites table a b) (r : Opposite (K:=K) other s.bands)
    (stop : b=.equality f) (lo : x.point=e.point) (hi : y.point=f.point)
    (open_ : HeldSites table (.equality e) a) (start : ∀ z, a=.equality z → e=z)
    (neg : Ioo e.point.1 a.point.1 ⊆ reverseZone T S K) :
    ∃ (t : Sites other (.equality x) (.equality y)) (u : Opposite (K:=G) table t.bands),
      inside t=(outside r).map Record.active ∧ outside u=stored open_++inside s := by
  induction s generalizing e x with
  | done a =>
    subst a
    obtain rfl := start f rfl
    have same := equality_inj (lo.trans hi.symm)
    subst x
    cases r
    rw [stored_loop]
    exact ⟨.done _,.done,rfl,rfl⟩
  | @step p q z cell tail ih =>
    cases cell with
    | forward p q arc sound width =>
      cases r with | forward _ _ more =>
      let next := open_.append (.step (.payload arc) (.done q))
      have records : stored next=stored open_++[⟨p,q,.payload arc⟩] := stored_append ..
      have zone := g.extend start neg sound
      cases q with
      | selected c =>
        obtain ⟨t,u,front,back⟩ := ih more stop lo next (by intro j h; cases h) zone
        refine ⟨t,u,front,?_⟩
        rw [back,records,List.append_assoc]
        rfl
      | equality j =>
        have w : e.point.1<j.point.1 := open_.order.trans_lt width
        have dist : j.point.1≤f.point.1 := by simpa only [stop,SiteEnd.point] using tail.order
        obtain ⟨v,mid⟩ := g.cross lo hi j ⟨w.le,dist⟩
        obtain ⟨t,u,front,back⟩ := ih more stop mid (.done _) (fun _ h => SiteEnd.equality.inj h)
          (by simp [SiteEnd.point])
        obtain ⟨out,res,first,last⟩ := finish next lo mid w zone t u
        refine ⟨out,res,first.trans front,?_⟩
        rw [last,records,back,List.append_assoc]
        rfl
    | reverse i j _ _ =>
      cases r with | reverse _ _ v w left right cells more =>
      have base := start i rfl
      subst e
      have same := equality_inj (lo.trans left.symm)
      subst x
      obtain ⟨t,u,front,back⟩ := ih more stop right (.done _) (fun _ h => SiteEnd.equality.inj h)
        (by simp [SiteEnd.point])
      obtain ⟨out,res,first,last⟩ := prepend cells (g.model v w i j left right) t u
      refine ⟨out,res,?_,?_⟩
      · rw [first,front]
        change _ = (stored cells++outside more).map Record.active
        rw [List.map_append]
      · rw [last,back,stored_loop open_]
        rfl

theorem turn {e f : X} {x y : Y} (g : Geometry S T G K)
    (s : Sites table (.equality e) (.equality f)) (r : Opposite (K:=K) other s.bands)
    (lo : x.point=e.point) (hi : y.point=f.point) :
    ∃ (t : Sites other (.equality x) (.equality y)) (u : Opposite (K:=G) table t.bands),
      Swapped s r t u := by
  obtain ⟨t,u,left,right⟩ := turn_from g s r rfl lo hi (.done _) (fun _ h => SiteEnd.equality.inj h)
    (by simp [SiteEnd.point])
  exact ⟨t,u,left,right⟩

theorem turn_paid {e f : X} {x y : Y} (g : Geometry S T G K)
    (s : Sites table (.equality e) (.equality f)) (r : Opposite (K:=K) other s.bands)
    (lo : x.point=e.point) (hi : y.point=f.point) :
    ∃ (t : Sites other (.equality x) (.equality y)) (u : Opposite (K:=G) table t.bands),
      Swapped s r t u ∧ t.certs=r.selections ∧ u.selections=s.certs ∧
      ∀ csp, archivePotential T S t.selected (u.selections.image PointCertificate.origin) t.energy u.energy csp ≤
        archivePotential S T s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp := by
  obtain ⟨t,u,swap⟩ := turn g s r lo hi
  exact ⟨t,u,swap,swap.selections.1,swap.selections.2,swap.reserve⟩

end Exchange

end DCH.Merger
