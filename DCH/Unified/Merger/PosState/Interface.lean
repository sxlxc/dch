module

public import DCH.Unified.Merger.PosState.Geometry
public import DCH.Unified.Merger.PosState.Access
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
namespace PosRep
variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}
    (rep : PosRep d dir I loc phi owned)
include rep

theorem geometry : ∀ᶠ t in levels,
    let J := evaluated t I
    J.Legal ∧ GeneralPosition J.points ∧ Disjoint J.left.toFinset J.right.toFinset ∧
    J.left.length = I.left.length + 4 ∧ J.right.length = I.right.length + 4 ∧
    Seeded J (404 * (9 + I.left.length + I.right.length)) ∧
    (hull I).map (TaggedPoint.eval t) = J.visible ∧ decode (hull I) = I.visible := by
  obtain ⟨_,_,a,sub⟩ := rep.inner
  exact a.geometry

theorem report {side : Bool} {p : Point} {L : List Point} (e : LegalReplace I side p L) :
    delta (hull I) (hull (I.replace side p L)) = I.report (I.replace side p L) :=
  hull_report rep.legal e

theorem certificates :
    ∃ band base reserve, CertifiedBands d band I loc base ∧
      Families I band base ∧ ∃ x y,
        phi = posPhi (potential I (selectedOrigins I) reserve) x y + C_conv * volume I := by
  obtain ⟨_,_,a,sub⟩ := rep.inner
  exact a.certificates

theorem search_chains (frame : Rows 10) :
    ∃ xs ys, SearchLane (owned ∪ frame) I false xs ∧ SearchLane (owned ∪ frame) I true ys ∧
      xs.map Site.point = I.left ∧ ys.map Site.point = I.right ∧
      ∀ z ∈ xs ++ ys, ∃ r, (owned ∪ frame).lookup z.node = some r ∧
        r 7 = .ptr z.addr ∧ r 8 = .nil ∧ r 9 = .nil := by
  obtain ⟨_,_,a,sub⟩ := rep.inner
  obtain ⟨rest,eq,_⟩ := DirectLinks.separate sub
  rw [eq,rows_union_assoc]
  exact a.search_chains (rest ∪ frame)

/-- The legacy direct view is exact off the reverse links. In particular every
locator row is physically identical in both views. -/
theorem toDirectLinks (frame : Rows 10) :
    ∃ i h root credit base g xs ys, Seed.Contains h owned ∧
      DirectLocatorInv d root I loc credit base ∧
      Reverse.Change true (xs ++ ys) base g ∧ i ∉ g ∧
      h = g.insert i (headerRow root xs ys) ∧ View d root I loc credit base xs ys ∧
      (∀ a ∈ xs ++ ys, (owned ∪ frame).lookup a.addr = base.lookup a.addr) ∧
      DLL (owned ∪ frame) 8 9 .nil (I.visible.map loc.locate) := by
  obtain ⟨i,h,a,sub⟩ := rep.inner
  obtain ⟨k,c,base,g,xs,ys,_,_,inv⟩ := a.parts
  have read : ∀ v ∈ xs ++ ys, (owned ∪ frame).lookup v.addr = base.lookup v.addr := by
    intro v m
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (inv.view.live v m)
    have rd := (inv.view.unchanged inv.reverse v m).trans lk
    have ne : v.addr ≠ i := fun e => inv.fresh (e ▸ Finmap.mem_of_lookup_eq_some rd)
    have hit := sub v.addr r (by rw [inv.eq,Finmap.lookup_insert_of_ne _ ne,rd])
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit,lk]
  refine ⟨i,h,k,c,base,g,xs,ys,sub,inv.view.direct,inv.reverse,inv.fresh,inv.eq,inv.view,read,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dll,_⟩ := inv.view.direct.layout
  have eq : ∀ j ∈ I.visible.map loc.locate, (owned ∪ frame).lookup j = base.lookup j := by
    intro j m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,n,_,e⟩ := inv.view.named p mp
    rw [← e];exact read _ n
  generalize I.visible.map loc.locate = zs at eq dll ⊢
  generalize (Word.nil : Word) = w at dll ⊢
  induction zs generalizing w with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨l,r,tl⟩ := dll
    refine ⟨?_,?_,ih (fun _ m => eq _ (.tail _ m)) _ tl⟩
    · simpa only [fieldAt,eq j List.mem_cons_self] using l
    simpa only [fieldAt,eq j List.mem_cons_self] using r

theorem reverse_after_hull (frame g : Rows 10)
    (keep : ∀ i, ∀ j : Fin 10, j.val < 8 → fieldAt g i j = fieldAt (owned ∪ frame) i j) :
    ∃ xs ys, SearchLane (owned ∪ frame) I false xs ∧ SearchLane (owned ∪ frame) I true ys ∧
      ∀ z ∈ xs ++ ys, fieldAt g z.node 7 = .ptr z.addr := by
  obtain ⟨xs,ys,a,b,_,_,rev⟩ := rep.search_chains frame
  refine ⟨xs,ys,a,b,?_⟩
  intro z m
  obtain ⟨r,rd,h7,_⟩ := rev z m
  rw [keep _ _ (by decide)]
  simp [fieldAt,rd,h7]

end PosRep

end DCH.Unified.Merger.PosState
