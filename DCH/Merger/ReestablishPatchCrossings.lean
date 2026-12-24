module

public import DCH.Merger.ReestablishLocalCrossings
import Mathlib.Tactic

/-! The two local occurrence lists suffice for the global finite equality
difference. The proof cancels the shared prefix, suffix and lower guard,
so none of these records must be visited by the machine. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Overlay GuardIndex CertificateEventDelta Set
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G

def Sites.rightCrossings {a b : Old} (s : Sites table a b) := s.records.filterMap (fun z => crossingOf (ownerKey z))

theorem Sites.right_keys {a b : Old} (s : Sites table a b) :
    s.rightCrossings=s.rowKeys.filterMap (fun k => crossingOf k.1) := by
  induction s with
  | done => rfl
  | @step a b c cell tail ih =>
    cases h : crossingOf (ownerKey b) <;> simp [Sites.rowKeys,Sites.rightCrossings,Sites.records,h] <;> exact ih

theorem Sites.crossing_tags {a b : Old} (s : Sites table a b) (width : a.point.1<b.point.1) :
    ((crossingPoints s).map finiteTag).toFinset=bandTags a.point.1 b.point.1 s.bands := by
  have proj : (fun z : Old => (siteContact z).map (fun e => e.point))=
      (fun z : Old => (crossingOf (ownerKey z)).toList) := by funext z;cases z <;> rfl
  have pts : ((a::s.records).flatMap siteContact).map (fun e => e.point)=crossingPoints s := by
    rw [List.map_flatMap];simp [proj,crossingPoints,List.filterMap_eq_flatMap_toList]
  have whole (e : EdgeEquality S V G) : e∈s.bands.flatMap SiteBand.handles ↔ e∈(a::s.records).flatMap siteContact := by
    rw [←List.mem_toFinset,s.all_handles width,List.mem_toFinset]
  ext z
  simp only [←pts,bandTags,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨e,mem,rfl⟩,rfl⟩
    have occurs := (whole e).mpr mem
    exact ⟨⟨e,occurs,rfl⟩,(column_order s.tiling).2 _ (List.mem_map_of_mem (f:=fun (e : EdgeEquality S V G) => e.point.1) occurs)⟩
  · rintro ⟨⟨e,occurs,rfl⟩,_⟩
    exact ⟨_,⟨e,(whole e).mp occurs,rfl⟩,rfl⟩

private theorem cancel_wings {α : Type} [DecidableEq α] (pre mid after_ now : List α) (nd : (pre++mid++after_).Nodup) :
    (pre++mid++after_).toFinset\(pre++now++after_).toFinset=mid.toFinset\now.toFinset := by
  obtain ⟨one,_,suffix⟩ := List.nodup_append.mp nd
  have head_ := (List.nodup_append.mp one).2.2
  ext v
  simp only [List.toFinset_append,Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
  have exclusion (member : v∈mid) : v∉pre ∧ v∉after_ :=
    ⟨fun m => head_ v m v member rfl,fun m => suffix v (List.mem_append_right _ member) v m rfl⟩
  tauto

private theorem Sites.crossing_split {a b p q : Old} {s : Sites table a b} (part : s.Local p q) :
    crossingPoints s=crossingPoints part.before++part.live.rightCrossings++part.after.rightCrossings := by
  have records := congrArg Sites.records part.same
  simp only [Sites.append_records] at records
  cases h : crossingOf (ownerKey a) <;> simp [crossingPoints,Sites.rightCrossings,records,h,List.append_assoc]

private theorem crossings_shape {a b : Old} (s : Sites table a b) :
    crossingPoints s=(crossingOf (ownerKey a)).toList++s.rightCrossings := by
  cases eq : crossingOf (ownerKey a) <;> simp [crossingPoints,Sites.rightCrossings,eq]

theorem ArchivePatch.local_differences {a b p q : Old} {whole : Sites table a b} {s : whole.Local p q}
    {a' b' : New} {next : Sites table a' b'} {written : ℕ} (h : ArchivePatch s next written) :
    ((crossingPoints whole).toFinset\(crossingPoints next).toFinset)=
      h.old.localPart.live.rightCrossings.toFinset\h.window.live.rightCrossings.toFinset ∧
    ((crossingPoints next).toFinset\(crossingPoints whole).toFinset)=
      h.window.live.rightCrossings.toFinset\h.old.localPart.live.rightCrossings.toFinset := by
  have left : crossingPoints h.window.before=crossingPoints h.old.front := by
    rw [crossings_shape,crossings_shape,h.initial,Sites.right_keys,Sites.right_keys,h.prefixKeys]
  have right : h.window.after.rightCrossings=h.old.back.rightCrossings := by
    rw [Sites.right_keys,Sites.right_keys,h.suffixKeys]
  have old := Sites.crossing_split h.old.localPart
  have new_ := Sites.crossing_split h.window
  rw [left,right] at new_
  have nodup {A B H} {tb : CandidateTable A} {a b : SiteEnd A B H} (sites : Sites tb a b) : (crossingPoints sites).Nodup :=
    sites.crossing_order.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [old,new_]
  exact ⟨cancel_wings _ _ _ _ (old ▸ nodup whole),cancel_wings _ _ _ _ (new_ ▸ nodup next)⟩

end DCH.Merger.Historical
