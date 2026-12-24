module

public import DCH.Merger.MarkerScheduleSpacing
public import DCH.Merger.HistoricalSlice
public import DCH.Merger.PhaseShoot
import Mathlib.Tactic

/-! A selected site supplies a point-certificate gap. An equality supplies just a marker. The next gap uses the facing ray intersections of consecutive sites. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

def SiteEnd.marks (p : Endpoint) : Finset Point := {p.toLeft,p.toRight}

def SiteEnd.own : Endpoint → List Gap
  | .selected c => MarkerSchedule.emit ⟨c.left,c.right,.point c⟩
  | .equality _ => []

def SiteEnd.between (p q : Endpoint) (w : SlabWitness S T H p.toRight q.toLeft) :=
  MarkerSchedule.emit ⟨p.toRight,q.toLeft,w⟩

theorem SiteEnd.own_schedule (p : Endpoint) :
    MarkerSchedule Z p.toLeft.1 p.toRight.1 p.marks p.own := by
  cases p with
  | selected c => exact MarkerSchedule.site ⟨c.left,c.right,.point c⟩ (c.origin_mem.1.trans c.origin_mem.2)
  | equality e =>
    exact MarkerSchedule.skip le_rfl (fun _ x => (lt_irrefl _ (x.1.trans x.2)).elim)
      (by simp [marks,toLeft,toRight])

theorem SiteEnd.exit_mem (p : Endpoint) : p.toLeft∈p.marks ∧ p.toRight∈p.marks := by simp [marks]

theorem MarkerSchedule.prepend (tail : MarkerSchedule Z q.toLeft.1 b E gs) (start : q.toLeft∈E)
    (ord : p.Ordered q) (w : SlabWitness S T H p.toRight q.toLeft) :
    MarkerSchedule Z p.toLeft.1 b (p.marks∪E) (p.own++p.between q w++gs) := by
  have mid := MarkerSchedule.site (Z:=Z) (S:=S) (T:=T) (H:=H)
    ⟨p.toRight,q.toLeft,w⟩ (SiteEnd.exits_ordered p q ord)
  have left := (p.own_schedule (Z:=Z)).append mid (fun _ => ⟨_,Finset.mem_union_left _ p.exit_mem.2,rfl⟩)
  have full := left.append tail (fun _ => ⟨_,Finset.mem_union_right _ start,rfl⟩)
  have eq : p.marks∪{p.toRight,q.toLeft}∪E=p.marks∪E := by
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    have := p.exit_mem
    grind
  rw [←eq]
  exact full

theorem MarkerSchedule.jump (tail : MarkerSchedule Z q.toLeft.1 b E gs) (start : q.toLeft∈E)
    (ord : p.toRight.1≤q.toLeft.1) (out : ∀x∈Ioo p.toRight.1 q.toLeft.1,x∉Z) :
    MarkerSchedule Z p.toLeft.1 b (p.marks∪E) (p.own++gs) := by
  have mid := MarkerSchedule.skip (S:=S) (T:=T) (H:=H) (E:=∅) ord out (by simp)
  have left := (p.own_schedule (Z:=Z)).append mid (fun _ => ⟨_,Finset.mem_union_left _ p.exit_mem.2,rfl⟩)
  simp only [Finset.union_empty,List.append_nil] at left
  exact left.append tail (fun _ => ⟨_,Finset.mem_union_right _ start,rfl⟩)

def endMarks (ends_ : Finset Endpoint) := ends_.biUnion SiteEnd.marks

theorem endMarks_union (L R : Finset Endpoint) : endMarks (L∪R)=endMarks L∪endMarks R := by
  simp [endMarks,Finset.union_biUnion]

theorem endMarks_fields (Q : Finset (PointCertificate S T H)) (X : Finset (EdgeEquality S T H)) :
    endMarks (ends Q X)=fields Q X := by
  rw [ends,endMarks_union]
  ext x
  simp only [endMarks,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image,fields,MarkerGap.selectedMarkers]
  constructor
  · rintro (⟨_,⟨c,mc,rfl⟩,hit⟩|⟨_,⟨e,me,rfl⟩,hit⟩)
    · simp only [SiteEnd.marks,SiteEnd.toLeft,SiteEnd.toRight,Finset.mem_insert,Finset.mem_singleton] at hit
      exact .inl (hit.elim (fun eq => .inl ⟨c,mc,eq.symm⟩) (fun eq => .inr ⟨c,mc,eq.symm⟩))
    · exact .inr ⟨e,me,by simpa [SiteEnd.marks,SiteEnd.toLeft,SiteEnd.toRight,eq_comm] using hit⟩
  · rintro ((⟨c,mc,rfl⟩|⟨c,mc,rfl⟩)|⟨e,me,rfl⟩)
    · exact .inl ⟨_,⟨c,mc,rfl⟩,(SiteEnd.exit_mem _).1⟩
    · exact .inl ⟨_,⟨c,mc,rfl⟩,(SiteEnd.exit_mem _).2⟩
    · exact .inr ⟨_,⟨e,me,rfl⟩,(SiteEnd.exit_mem _).1⟩

end DCH.Merger
