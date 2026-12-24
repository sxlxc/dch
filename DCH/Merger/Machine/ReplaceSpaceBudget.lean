module

public import DCH.Merger.ReportCredit
public import DCH.Merger.Machine.ReplaceInteriorRun
public import DCH.Merger.ArchiveSpace

/-! Space for finite-event publication, including the transient caller packet and the report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

theorem source_count (I : Inputs) (d : Bool) :
    (I.side (!d)).toFinset.card+(I.side d).toFinset.card≤I.left.length+I.right.length := by
  apply (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans
  cases d <;> simp [Inputs.side,Nat.add_comm]

theorem event_count (I : Inputs) : I.eventSet.card≤I.left.length+I.right.length+4 := by
  have hits := meetings_linear I.left I.right
  have ends : (sideEvents I.left I.right).length≤4 := List.length_filterMap_le ..
  apply (List.toFinset_card_le _).trans
  rw [EventLinks.sortedEvents,(EventLinks.addSides_spec ..).1.length_eq,List.length_append,finiteEvents,List.length_map]
  omega

def packetScale := 150+probeCost+stepLimit

theorem packet_space {n m z innerCount births out N : ℕ}
    (size : 1≤N) (a : n≤N) (b : m≤N) (c : z≤N) (h : innerCount≤z) (new_ : births≤N) (report : out≤N) :
    packetHeap n m z innerCount births out ≤ packetScale*N := by
  have probe : probeCost≤probeCost*N := Nat.le_mul_of_pos_right _ size
  have steps := Nat.mul_le_mul_left stepLimit c
  unfold packetHeap packetScale packetCost batchCost
  simp only [Nat.add_mul,Nat.one_mul]
  omega

def phaseSpace (csp : ℕ) :=
  214*(68+7*(csp+3))+214*(175+3*csp+11415+6*(csp+3))+26*207+170*213

theorem phase_space {n csp N effort entry old : ℕ}
    (cost : entry+effort≤214*old+214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213)
    (archive : old≤(68+7*(csp+3))*N) (size : 1≤N) (len : n≤N) :
    entry+effort≤phaseSpace csp*N := by
  have a := Nat.mul_le_mul_left (175+3*csp) len
  have b := Nat.mul_le_mul_left (csp+3) len
  unfold phaseFee at cost
  unfold phaseSpace
  simp only [Nat.add_mul,Nat.mul_assoc] at archive cost a b ⊢
  omega

def interiorScale (csp : ℕ) := 528*phaseSpace csp+98552+packetScale*(phaseSpace csp+170)

theorem scratch_space {n m z innerCount out effort entry csp : ℕ}
    (sized : entry+effort ≤ phaseSpace csp*(1+I.left.length+I.right.length+L.length))
    (raw : n≤effort+168) (past : m≤26) (rows : z≤n+2) (inside : innerCount≤z)
    (reported : out≤(J).visible.length) :
    interiorScratch I d entry effort L.length+
      packetHeap n m z innerCount (finiteTags (J) \ finiteTags I).card out ≤
      interiorScale csp*(1+I.left.length+I.right.length+L.length) := by
  let N := 1+I.left.length+I.right.length+L.length
  have old_size := source_count I d
  have col := columnPotential_le (I.side (!d)).toFinset (I.side d).toFinset
  have next_size := result_count I d p L
  have output := reported.trans (visible_length (J))
  have changes := (Finset.card_le_card (Finset.sdiff_subset (s:=finiteTags (J)) (t:=finiteTags I))).trans
    ((Finset.card_filter_le ..).trans (event_count (J)))
  have bound : packetHeap n m z innerCount (finiteTags (J) \ finiteTags I).card out ≤
      packetScale*((phaseSpace csp+170)*N) := by
    apply packet_space _ _ _ _ inside <;> rw [Nat.add_mul] <;> unfold N <;> omega
  change _ ≤ interiorScale csp*N
  rw [interiorScale,Nat.add_mul,Nat.mul_assoc packetScale,Nat.add_mul,Nat.mul_assoc 528]
  unfold interiorScratch dualScratch N at *
  omega

end DCH.Merger.Physical.PaperReplace
