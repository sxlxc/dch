module

public import DCH.Unified.Merger.PosState.Search
public import DCH.Unified.Merger.CertRefine.Decomposition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PerturbBridge Filter

namespace Inner
variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}
    (rep : Inner d dir I loc phi owned)
include rep

theorem geometry : ∀ᶠ t in levels,
    let J := evaluated t I
    J.Legal ∧ GeneralPosition J.points ∧ Disjoint J.left.toFinset J.right.toFinset ∧
    J.left.length = I.left.length + 4 ∧ J.right.length = I.right.length + 4 ∧
    Seeded J (404 * (9 + I.left.length + I.right.length)) ∧
    (hull I).map (TaggedPoint.eval t) = J.visible ∧ decode (hull I) = I.visible := by
  filter_upwards [supported I.points,seeded rep.legal] with t sup seed
  obtain ⟨hs,C,hc⟩ := sup
  have sub := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) rep.legal
  refine ⟨?_,?_,?_,by simp [evaluated,west,wrap],by simp [evaluated,east,wrap],seed⟩
  · rw [paint t I C hc];exact C.legal sub good _
  · rw [paint t I C hc];exact C.gp sub good _
  rw [paint t I C hc];exact C.disjoint sub _

theorem report {side : Bool} {p : Point} {L : List Point} (e : LegalReplace I side p L) :
    delta (hull I) (hull (I.replace side p L)) = I.report (I.replace side p L) :=
  hull_report rep.legal e

theorem toDirectLinks :
    ∃ root credit h g xs ys, DirectLocatorInv d root I loc credit h ∧
      Reverse.Change true (xs ++ ys) h g ∧ dir ∉ g ∧
      owned = g.insert dir (headerRow root xs ys) ∧
      Roots h root xs ys ∧ Linked h xs ys ∧ Linked h ys xs ∧
      DLL h 8 9 .nil (I.visible.map loc.locate) := by
  obtain ⟨i,k,h,g,xs,ys,_,_,a⟩ := rep.parts
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dll,_⟩ := a.view.direct.layout
  exact ⟨i,k,h,g,xs,ys,a.view.direct,a.reverse,a.fresh,a.eq,a.view.roots,
    a.view.left,a.view.right,dll⟩

theorem search_chains (frame : Rows 10) :
    ∃ xs ys, SearchLane (owned ∪ frame) I false xs ∧ SearchLane (owned ∪ frame) I true ys ∧
      xs.map Site.point = I.left ∧ ys.map Site.point = I.right ∧
      ∀ z ∈ xs ++ ys, ∃ r, (owned ∪ frame).lookup z.node = some r ∧
        r 7 = .ptr z.addr ∧ r 8 = .nil ∧ r 9 = .nil := by
  obtain ⟨_,_,_,_,xs,ys,_,_,a⟩ := rep.parts
  obtain ⟨_,o,l,r⟩ := a.view.lanes
  exact ⟨xs,ys,a.searchLane o l frame,a.searchLane o r frame,l.points,r.points,
    fun z m => a.reverse_read z m frame⟩

theorem certificates :
    ∃ band base reserve, CertifiedBands d band I loc base ∧
      Families I band base ∧ ∃ x y,
        phi = posPhi (potential I (selectedOrigins I) reserve) x y + C_conv * volume I := by
  obtain ⟨_,_,_,_,_,_,x,y,a⟩ := rep.parts
  obtain ⟨_,_,_,raw,_⟩ := a.view.direct.layout
  obtain ⟨_,_,_,_,_,_,idx,_⟩ := raw.parts
  obtain ⟨band,base,_,p,_,cert,_,_,_,_,rfl,eq⟩ := idx.parts
  exact ⟨band,base,p,cert,cert.families,x,y,by rw [a.deposit,eq]⟩

end Inner

end DCH.Unified.Merger.PosState
