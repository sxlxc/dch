module
public import DCH.Unified.Merger.SpineFront.PassageCover
import Mathlib.Tactic

/-! The physical entry and exit observations give a legal bracket for the pivot's old owner, including when its endpoints are historical. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

open Passage
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out

theorem Forecast.picked_bracket (edit : PerturbedEdit I K b p xs J G flip)
    (old : ∀ z ∈ y.cuts b, ∀ q ∈ [z.left.point,z.right.point],
      q ∈ (y.lane b).map Loc.point → q ∈ (x.lane b).map Loc.point) (mc : c ∈ y.cuts b)
    (mz : z ∈ x.cuts b) (addr : c.addr = z.addr)
    (left : c.left = z.left) (right : c.right = z.right)
    (owner : a.pivot.shortcut = some c.addr)
    {v w : Loc} (br : Bracket (x.lane b) z v w) :
    Bracket (y.lane b) c ((picked lo a.pivot hi vs false).getD v)
      ((picked lo a.pivot hi vs true).getD w) := by
  obtain ⟨pre,tail,past,now⟩ := out.span
  have hit := out.hit edit.pivot.2.2.2 mc
  have on := owner.trans (congrArg some addr)
  obtain ⟨ml,mr⟩ := outer past br on
  have lv : v ∈ y.lane b := by rw [now];exact List.mem_append_left _ (List.mem_append_left _ ml)
  have rw' : w ∈ y.lane b := by rw [now];exact List.mem_append_right _ mr
  let L := (picked lo a.pivot hi vs false).getD v
  let R := (picked lo a.pivot hi vs true).getD w
  have run : ∀ᶠ τ in levels, Covers τ (y.lane b) c L R ∧
      (v.point = c.left.point → L = v) ∧ (w.point = c.right.point → R = w) := by
    filter_upwards [TieBookWrapper.padded edit.pivot.2.2.1 K,post.logical.cert,out.exact,
      TieBookWrapper.padded edit.pivot.2.2.2 G] with τ before cert model pad
    obtain ⟨west,east⟩ := both past now (cert.directions b) before.legal br on mz
      (by rwa [←addr])
    obtain ⟨geo,src,own⟩ := model b
    let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,geo.valid c mc⟩
    have ev : c.symbolic.evalOption τ = some k :=
      SymbolicCreate.SymShortcut.evalOption_eq_some rfl rfl
    have test (u) (m : u ∈ y.lane b) : u.shortcut = some c.addr ↔ high τ k u := by
      rw [own _ m c mc,Above,ev]
      simp [high,abscissa,Loc.eval]
    obtain ⟨ok,lEnd,rEnd⟩ := Passage.range (src.trans (pad.legal.side_canonical b)) test owner west east
    obtain ⟨lBound,rBound⟩ := towards (p:=a.pivot) now ok.2.2.2.2.1 ml mr
    refine ⟨ok,fun tip => lEnd v lv lBound ?_,fun tip => rEnd w rw' rBound ?_⟩
    · have eq : v.eval τ = k.left := congrArg (TaggedPoint.eval τ) tip
      simp [abscissa,eq,Shortcut.height]
    have eq : w.eval τ = k.right := congrArg (TaggedPoint.eval τ) tip
    rw [abscissa,eq,Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    exact le_of_eq (by ring)
  obtain ⟨τ,ok,lEnd,rEnd⟩ := run.exists
  refine ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,?_,?_,hit,run.mono fun _ h => h.1.2.2.2.2⟩
  · intro m
    have mem := old c mc _ (by simp : c.left.point ∈ [c.left.point,c.right.point]) m
    rw [left] at mem
    have e := (br.leftTip mem).trans (congrArg Loc.point left.symm)
    exact (congrArg Loc.point (lEnd e)).trans e
  intro m
  have mem := old c mc _ (by simp : c.right.point ∈ [c.left.point,c.right.point]) m
  rw [right] at mem
  have e := (br.rightTip mem).trans (congrArg Loc.point right.symm)
  exact (congrArg Loc.point (rEnd e)).trans e

end DCH.Unified.Merger.SpineFront
