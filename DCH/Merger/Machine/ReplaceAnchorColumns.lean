module

public import DCH.Merger.Machine.ReplacePreparedWindow
public import DCH.Merger.ReestablishExtension

/-! The two surviving source anchors cannot be equality columns.
They can therefore bound the first-phase router on inward calls. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Mem}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


theorem WindowGeometry.anchor_columns (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) :
    (∀z : EdgeEquality S T G,z.point.1≠x.left.1) ∧
    (∀z : EdgeEquality S T G,z.point.1≠x.right.1) := by
  have bounds (K : Inputs) (geo : GeneralPosition K.points) (dis : exclusive K) :
      GeneralPosition ((K.side (!d)).toFinset∪(K.side d).toFinset : Finset Point) ∧
      Disjoint (K.side (!d)).toFinset (K.side d).toFinset := by
    cases d
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using geo,dis.symm⟩
    · exact ⟨geo,dis⟩
  obtain ⟨geom,sep⟩ := bounds J gp ex
  rw [fixedSide] at geom sep
  have width := (x.edit.old_left_link x.low).2.2.1.trans (x.edit.old_right_link x.high).2.2.1
  have left := (x.edit.after.vertices x.left).mp (by simp [SpliceView.newList,x.low])
  have right := (x.edit.after.vertices x.right).mp (by simp [SpliceView.newList,x.high])
  constructor
  · intro z eq
    exact opposite_avoids z left (x.dom _ (by rw [eq];exact ⟨x.lo,width.le.trans x.hi⟩)).2 geom sep x.cuts eq
  · intro z eq
    exact opposite_avoids z right (x.dom _ (by rw [eq];exact ⟨x.lo.trans width.le,x.hi⟩)).2 geom sep x.cuts eq

end DCH.Merger.Physical.PaperReplace
