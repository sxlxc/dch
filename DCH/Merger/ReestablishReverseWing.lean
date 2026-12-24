module

public import DCH.Merger.ReestablishReverseOrigins
public import DCH.Merger.ReestablishFrame
public import DCH.Merger.ForwardSearchSlots
import Mathlib.Tactic

/-! Frame both archives on a strict exterior wing. The historical forward
cells and their attached reverse streaks stay aligned. The reverse archive
also splits and rejoins along any list boundary with additive energy. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {K G : Finset Shortcut} {tab : CandidateTable V}
local notation "Band_" => SiteBand S V G

/-- The physical splitter payloads of one reverse segment, in linked order. -/
abbrev ReverseCode := Point × Point × List Historical.SearchSlot

def Opposite.codes {bs : List Band_} : Opposite (K:=K) tab bs → List ReverseCode
  | .done => []
  | .forward _ _ t => t.codes
  | .reverse _ _ a b _ _ s t => (a.point,b.point,Historical.ReverseWing.tokens s)::t.codes

def Opposite.energy {bs : List Band_} : Opposite (K:=K) tab bs → ℕ
  | .done => 0
  | .forward _ _ t => t.energy
  | .reverse _ _ _ _ _ _ s t => s.energy+t.energy

def Opposite.append {A B : List Band_} : Opposite (K:=K) tab A → Opposite (K:=K) tab B → Opposite (K:=K) tab (A++B)
  | .done,t => t
  | .forward p q s,t => .forward p q (s.append t)
  | .reverse e f a b lo hi cells s,t => .reverse e f a b lo hi cells (s.append t)

theorem Opposite.append_energy {A B : List Band_} (s : Opposite (K:=K) tab A) (t : Opposite (K:=K) tab B) : (s.append t).energy=s.energy+t.energy := by
  induction s with | done => simp [append,energy] | forward p q s ih => exact ih | reverse e f a b x y c s ih => simp only [append,energy,ih,Nat.add_assoc]

theorem Opposite.split {A B : List Band_} (prior : Opposite (K:=K) tab (A++B)) :
    ∃ (s : Opposite (K:=K) tab A) (t : Opposite (K:=K) tab B), s.energy+t.energy=prior.energy := by
  induction A with
  | nil => exact ⟨.done,prior,Nat.zero_add _⟩
  | cons b A ih =>
    cases prior with
    | forward p q prior =>
      obtain ⟨s,t,cost⟩ := ih prior
      exact ⟨.forward p q s,t,cost⟩
    | reverse e f a b x y cells prior =>
      obtain ⟨s,t,cost⟩ := ih prior
      exact ⟨.reverse e f a b x y cells s,t,by change cells.energy+s.energy+t.energy=cells.energy+prior.energy; omega⟩

theorem Opposite.append_origins {A B : List Band_} (s : Opposite (K:=K) tab A) (t : Opposite (K:=K) tab B) :
    (s.append t).selections.image PointCertificate.origin=s.selections.image PointCertificate.origin∪t.selections.image PointCertificate.origin := by
  induction s with
  | done => simp [append,selections,ends]
  | forward p q s ih => exact ih
  | reverse e f a b l r cells s ih =>
    change (Opposite.reverse e f a b l r cells (s.append t)).selections.image PointCertificate.origin=_
    rw [Opposite.reverse_origins,Opposite.reverse_origins,ih,Finset.union_assoc]

namespace Historical
variable {v : SpliceView} {l r : Point} {d : Bool} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
local notation "off" => ReverseWing.Before (l:=l) (r:=r) (d:=d)

/-- Keys shared by consecutive archives after an owner survives an edit. -/
def ownerKey {A B : Finset Point} {H : Finset Shortcut} : SiteEnd A B H → Point ⊕ Point
  | .selected c => .inl c.origin
  | .equality e => .inr e.point

def Cell.crossingKeys {a b : Old} : Cell table a b → Option (Point × Point)
  | .forward .. => none
  | .reverse e f .. => some (e.point,f.point)

/-- Each cell names its right guard and its two incoming equality events, if any. -/
def Sites.rowKeys {a b : Old} : Sites table a b → List ((Point ⊕ Point) × Option (Point × Point))
  | .done _ => []
  | .step (q:=m) c t => (ownerKey m,c.crossingKeys)::t.rowKeys

@[simp] theorem retype_ownerKey (w : ReverseWing v V T l r d) (shrunk : upperClosure T⊆upperClosure V)
    (p : Old) (stable : StableEnd v p) : ownerKey (retype w.edit shrunk p stable)=ownerKey p := by cases p <;> rfl

theorem Sites.frame_both {p q : Old} (sites : Sites table p q) (prior : Opposite (K:=K) tab sites.bands)
    (w : ReverseWing v V T l r d) (shrunk : upperClosure T⊆upperClosure V) (newTable : CandidateTable T)
    (hp : off p.point.1) (hq : off q.point.1) (stable : ∀ s∈p::sites.records, StableEnd v s)
    (model : RoofSite S T U G p.point.1 q.point.1) :
    ∃ (next : Sites table (retype w.edit shrunk p (stable _ List.mem_cons_self)) (retype w.edit shrunk q (stable _ sites.last_record)))
      (reverse : Opposite (K:=K) newTable next.bands),
      next.energy=sites.energy ∧ next.selected=sites.selected ∧ next.cuts=sites.cuts ∧ next.rowKeys=sites.rowKeys ∧
      next.slots=sites.slots ∧ reverse.energy=prior.energy ∧ reverse.codes=prior.codes ∧ reverse.selections.image PointCertificate.origin=prior.selections.image PointCertificate.origin := by
  induction sites with
  | done p => cases prior; exact ⟨.done _,.done,rfl,retype_selected w.edit shrunk p _,rfl,rfl,rfl,rfl,rfl,by simp [Opposite.selections,Opposite.ends]⟩
  | @step p m q c tail ih =>
    have here := stable p List.mem_cons_self
    have rest (z) (h : z∈m::tail.records) : StableEnd v z := stable z (List.mem_cons_of_mem _ h)
    have mid := w.within hp hq ⟨c.width.le,tail.order⟩
    have localModel := model.restrict le_rfl tail.order
    have tailModel := model.restrict c.width.le le_rfl
    cases c with
    | forward p m archive sign width =>
      cases prior with
      | forward _ _ prior =>
        obtain ⟨back,rev,energy,sel,cuts,keys,slots,bank,identical,oldChosen⟩ := ih prior mid hq rest tailModel
        let head := retypeCell (table:=table) w.edit shrunk here (rest m List.mem_cons_self) (.forward p m archive sign width) localModel
        refine ⟨.step head back,.forward _ _ rev,congrArg₂ Nat.add (retypeCell_energy w.edit shrunk _ _ _ _) energy,
          congrArg₂ (·∪·) (retype_selected w.edit shrunk p _) sel,congrArg₂ List.cons (congrArg Prod.fst (retype_point w.edit shrunk m _)) cuts,
          congrArg₂ List.cons (Prod.ext (retype_ownerKey w shrunk m _) rfl) keys,
          by rw [Sites.slots,Sites.slots,slots]; exact retype_save w.edit shrunk _ _ _ _ _,bank,identical,oldChosen⟩
    | reverse e f width sign =>
      cases prior with
      | reverse _ _ a b ea fb old prior =>
        obtain ⟨back,rev,energy,sel,cuts,keys,slots,bank,identical,oldChosen⟩ := ih prior mid hq rest tailModel
        have al : off a.point.1 := ea ▸ hp
        have br : off b.point.1 := fb ▸ mid
        obtain ⟨keep,cursors,leaves,picks⟩ := w.sites_marks (p:=.equality a) (q:=.equality b) al br old newTable
        let head := retypeCell (table:=table) w.edit shrunk here (rest _ List.mem_cons_self) (.reverse e f width sign) localModel
        let renew (z : EdgeEquality S V G) (h : ¬v.InEdit z.point.1) : EdgeEquality S T G :=
          ⟨z.point,z.l,z.r,z.edge,z.along,z.column,Classical.byContradiction (fun lost => h (w.edit.lost_in_edit shrunk z.facing lost))⟩
        refine ⟨.step head back,.reverse (renew e here) (renew f (rest _ List.mem_cons_self)) (w.crossing a al) (w.crossing b br) ea fb keep rev,
          congrArg₂ Nat.add (retypeCell_energy w.edit shrunk _ _ _ _) energy,congrArg₂ (·∪·) (retype_selected w.edit shrunk _ _) sel,
          congrArg₂ List.cons (congrArg Prod.fst (retype_point w.edit shrunk _ _)) cuts,
          congrArg₂ List.cons (Prod.ext (retype_ownerKey w shrunk (.equality f) (rest _ List.mem_cons_self)) rfl) keys,
          by rw [Sites.slots,Sites.slots,slots]; exact retype_save w.edit shrunk _ _ _ _ _,congrArg₂ Nat.add leaves bank,?_,?_⟩
        · exact congrArg₂ List.cons
            (congrArg (fun xs => (a.point,b.point,xs)) cursors) identical
        exact (Opposite.reverse_origins (e:=renew e here) (f:=renew f (rest _ List.mem_cons_self)) (u:=w.crossing a al) (v:=w.crossing b br) ea fb keep rev).trans
          ((congrArg₂ (·∪·) picks oldChosen).trans (Opposite.reverse_origins ea fb old prior).symm)

end Historical
end DCH.Merger
