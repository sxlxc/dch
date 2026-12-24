module

public import DCH.Merger.ArchiveRows
public import DCH.Merger.ReestablishBalancedBudget

/-! Linear space for both archives. Count one unit for every forward
record, reverse segment and reverse cell, plus the rows in all slices.
The credit bound follows for the same archived splitter states. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ArchiveSpace
open Set Overlay OracleArray TreeSplitter Historical
open scoped Classical
variable {S V R : Finset Point} {G K : Finset Shortcut} {l x r : ℝ}

variable {table : CandidateTable S} {tab : CandidateTable V}
local notation "End" => SiteEnd S V G

def rows {p q : End} : Cell table p q → ℕ
  | .forward _ _ arc .. => storedRows arc.cell
  | .reverse .. => 0

def forwardRows {p q : End} : Sites table p q → ℕ
  | .done _ => 0
  | .step c tail => rows c+forwardRows tail

def volume {p q : End} (s : Sites table p q) (rev : Opposite (K:=K) tab s.bands) :=
  s.records.length+forwardRows s+rev.blocks.length+(rev.blocks.map fun z => heldVolume z.cells).sum

theorem total {p q : End} (s : Sites table p q) (rev : Opposite (K:=K) tab s.bands)
    (first : S⊆R) (second : V⊆R)
    (f : Encloses R S V p.point.1 q.point.1 G)
    (g : Encloses R V S p.point.1 q.point.1 K) :
    volume s rev≤6*columns R p.point.1 q.point.1 ∧
    s.energy+rev.energy≤34*columns R p.point.1 q.point.1 := by
  induction s with
  | done => cases rev; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @step a b c cell tail ih =>
    have width := cell.width
    have pos := occupied (f b ⟨width.le,tail.order⟩) width
    have add := split R _ _ _ width.le tail.order
    have rest (r : Opposite (K:=K) tab tail.bands) :=
      ih r (fun u m => f u ⟨width.le.trans m.1,m.2⟩) (fun u m => g u ⟨width.le.trans m.1,m.2⟩)
    cases cell with
    | forward p q arc sound gap =>
      cases rev with
      | forward _ _ rest_ =>
        obtain ⟨size,bill⟩ := stored_cost arc.cell first
        obtain ⟨storage,cost⟩ := rest rest_
        simp only [volume,Sites.records,List.length_cons,forwardRows,rows,Opposite.blocks,
          Sites.energy,Cell.energy,Opposite.energy] at storage ⊢
        omega
    | reverse e h w old =>
      cases rev with
      | reverse _ _ u v lo hi cells rest_ =>
        obtain ⟨size,bill⟩ := held_total cells second (by
          simp only [SiteEnd.point,lo,hi]
          exact fun z m => g z ⟨m.1,m.2.trans tail.order⟩)
        obtain ⟨storage,cost⟩ := rest rest_
        simp only [volume,Sites.records,List.length_cons,forwardRows,rows,Opposite.blocks,
          Sites.energy,Cell.energy,Opposite.energy,List.map_cons,List.sum_cons,SiteEnd.point,lo,hi]
          at storage cost size bill pos add ⊢
        omega

theorem linear {p q : End} (s : Sites table p q) (rev : Opposite (K:=K) tab s.bands)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V))
    (other : ∀k∈K,k.Local (upperClosure V) (upperClosure S))
    (dom : ∀x∈Icc p.point.1 q.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x)
    (csp : ℕ) :
    volume s rev≤12*(S.card+V.card) ∧
    archivePotential S V s.selected (rev.selections.image PointCertificate.origin) s.energy rev.energy csp≤
      (68+7*(csp+3))*(S.card+V.card) := by
  obtain ⟨f,g⟩ := enclosed gp dis cuts other dom
  obtain ⟨size,bill⟩ := total (R:=support S V) s rev
    (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
    (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)) f g
  have cap : columns (support S V) p.point.1 q.point.1≤2*(S.card+V.card) :=
    (Finset.card_filter_le ..).trans (support_size S V)
  have credits := certificatePotential_le S V s.selected (rev.selections.image PointCertificate.origin) csp
  rw [Nat.mul_comm] at credits
  rw [archivePotential,Nat.add_mul,Nat.mul_assoc 7]
  omega

end DCH.Merger.ArchiveSpace
