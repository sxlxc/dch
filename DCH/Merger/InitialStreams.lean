module

public import DCH.Merger.InitialHandles
public import DCH.Merger.HeldSegments
import Mathlib.Tactic

/-! The batch of genuine streaks keeps the resumable handles returned by
the initial splitter calls. Grouping takes place once, on the ordered
list of crossings and selected vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical OracleArray TreeSplitter
open scoped Classical

namespace Seeding
variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {p q b : SiteEnd S T G} {Q : Finset (PointCertificate S T G)}
local notation "P" => SiteEnd S T G
local notation "C" => PointCertificate S T G
local notation "X" => EdgeEquality S T G
local notation "D" => discretize T G

local notation "Arr" => ColumnArray (UpperChain S)
local notation "Block_" => HeldSegment T G table

def columns (h : Block_) : ColumnBand := (h.a.point.1,h.b.point.1)

def profiles (cs : List C) (bs : List ColumnBand) :=
  bs.map fun g => (g,cs.filter (certIn g))

/-- The cost of splitting the candidate table and probing all closed
handles is exactly the one recorded by the two nested creation loops. -/
inductive Load (table : CandidateTable S) (cs : List C) :
    Arr → List (HeldSegment T G table) → Arr → ℕ → ℕ → Prop
  | done (arr : Arr) : Load table cs arr [] arr 0 0
  | step {arr mid last : Arr} {e f : X} {tail : List (HeldSegment T G table)}
      {s : StoredSites (.equality e) (.equality f)} {r : HeldSites table (.equality e) (.equality f)}
      (keys : s.cuts=(cs.filter (certIn (e.point.1,f.point.1))).map (fun v => v.origin.1)++[f.point.1])
      (framed : s.Framed table) (trace : SeedTrace table arr s mid n)
      (keep : Carries table s r) (rest : Load table cs mid tail last k cost) :
      Load table cs arr (⟨e,f,r⟩::tail) last (n+k) (r.energy+cost)

variable {cs : List (PointCertificate S T G)} {bs : List ColumnBand}
  {arr last : ColumnArray (UpperChain S)} {work energy : ℕ} {pieces : List (HeldSegment T G table)}

theorem Load.seeds (run : Load table cs arr pieces last work energy) :
    BandSeeds table arr (profiles cs (pieces.map columns)) last work energy := by
  induction run with
  | done => exact .done _
  | step keys frame trace keep rest ih =>
    rw [keep.credit]
    exact .step _ _ _ keys frame trace ih

theorem Load.ordinary_tokens (run : Load table cs arr pieces last work energy) :
    ∀b∈pieces,(Exchange.stored b.cells).map Exchange.Record.active=Exchange.stored b.cells := by
  induction run with
  | done => simp
  | step _ _ _ keep _ ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|later
    · exact keep.active
    · exact ih z later

theorem load {groups_ : List (ColumnBand × List (PointCertificate S T G))}
    (maximal : PointCertificate.Maximal cs.toFinset)
    (sorted : cs.Pairwise (fun a b => a.origin.1<b.origin.1))
    (seed : BandSeeds table arr groups_ last work energy)
    (match_ : groups_=profiles cs bs)
    (ordinary : ∀b∈bs,Ordinary (S:=S) (T:=T) (H:=G) b) :
    ∃parts : List Block_, parts.map columns=bs ∧ Load table cs arr parts last work energy := by
  induction seed generalizing bs with
  | done =>
    cases bs with
    | nil => exact ⟨[],rfl,.done _⟩
    | cons => cases match_
  | step e f sites keys frame trace rest ih =>
    cases bs with
    | nil => cases match_
    | cons b bs =>
      have same := List.cons.inj match_
      obtain ⟨col,sel⟩ := Prod.mk.inj same.1
      change (e.point.1,f.point.1)=b at col
      subst b
      obtain ⟨i,j,at_,width,inside⟩ := ordinary _ List.mem_cons_self
      have eq := Prod.mk.inj at_
      have ei : e=i := SiteEnd.equality.inj
        (SiteEnd.column_injective (a₁:=.equality e) (a₂:=.equality i) eq.1)
      have fj : f=j := SiteEnd.equality.inj
        (SiteEnd.column_injective (a₁:=.equality f) (a₂:=.equality j) eq.2)
      subst i j
      rw [sel] at keys
      obtain ⟨held,saved⟩ := seeded sites frame inside width cs maximal sorted keys
      obtain ⟨more,cols,run⟩ := ih same.2 (fun z h => ordinary z (.tail _ h))
      refine ⟨⟨e,f,held⟩::more,congrArg (_::·) cols,?_⟩
      rw [←saved.credit]
      exact .step keys frame trace saved run

end Seeding

end DCH.Merger
