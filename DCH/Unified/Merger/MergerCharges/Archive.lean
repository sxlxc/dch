module

public import DCH.Unified.Merger.MergerCharges.Drops
public import DCH.Merger.ReestablishComplete


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open Historical Overlay TreeSplitter GuardIndex

/-- Numeric and selection data retained from a two-pass publication. -/
structure Publication where
  forward : Finset Point
  reverse : Finset Point
  energy : ℕ
  raw : ℕ
  retired : ℕ
  emitted : ℕ
  work : ℕ

def directional (S T a : Finset Point) := ∑ x ∈ S, (phase S T a x).credit factor

structure Passes (S V T a b : Finset Point) (limit : ℕ) (u : Publication) : Prop where
  stationary : ∀ x ∈ S, x ∈ a → x ∈ interior (upperClosure T) → x ∈ u.forward
  edited : ∀ x ∈ T, x ∈ b → x ∈ u.reverse
  bands : u.raw ≤ u.work + 168
  short : u.retired ≤ 26
  paid : PublicationBudget u.retired u.emitted u.work
    (u.energy + 7 * directional S T u.forward + directional T S u.reverse) limit

section
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
    {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
    {a b i j : SiteEnd S V G} {all : Sites table a b} {s : all.Local i j}
    {prior : Opposite (K:=K) oldTab all.bands}
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)}
    {limit : ℕ}

/-- Project the actual statistics of the same publication witnessed by Complete.
The raw bands and both record lists are retained for matching renewal tapes. -/
theorem of_complete (run : s.Complete v prior arr back rows l r factor limit) :
    ∃ (raw : List (SiteBand S T G)) (start stop : SiteEnd S T G)
      (f : Sites table start stop) (b' : Opposite (K:=K) rows f.bands)
      (patch : ArchivePatch s f raw.length) (work : ℕ),
      Passes S V T all.selected (prior.selections.image PointCertificate.origin) limit
        ⟨f.selected,b'.selections.image PointCertificate.origin,f.energy + b'.energy,
          raw.length,patch.old.localPart.live.records.length,patch.window.live.records.length,work⟩ := by
  obtain ⟨_,raw,_,_,_,_,_,_,_,rest⟩ := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,start,stop,f,b',_,_,_,_,edited,patch,rest⟩ := rest
  obtain ⟨_,_,_,_,_,_,_,bands,short,paid,kept,_⟩ := rest
  exact ⟨raw,start,stop,f,b',patch,_,kept,edited,bands,short,paid⟩

end

/-- Project the two directional origins onto a single coordinate ledger.
Only the appropriate source can affect the phase at an interior point. -/
def project (S V a b : Finset Point) := (S ∩ a) ∪ (V ∩ b)

private theorem outside {P : Inputs} (legal : P.Legal) (g : Bool) {x : Point}
    (inside : x ∈ interior (upperClosure (P.side g).toFinset)) :
    x ∉ (P.side g).toFinset := by
  intro h
  have v := mem_upperChain.mp (legal.side_canonical g ▸ List.mem_toFinset.mp h)
  exact (interior_iff_roof.mp inside).2.ne (RoofSite.vertex_height v)

private theorem projected_bank {P : Inputs} (legal : P.Legal) (g : Bool)
    (a b : Finset Point) :
    let S := (P.side (!g)).toFinset
    let V := (P.side g).toFinset
    let sel := project S V a b
    bank P sel (!g) = directional S V a ∧ bank P sel g = directional V S b := by
  dsimp only
  unfold bank ownerCredit directional
  rw [Bool.not_not]
  constructor
  · apply Finset.sum_congr rfl
    intro x m
    by_cases h : x ∈ interior (upperClosure (P.side g).toFinset)
    · simp only [phase,m,h,project,Finset.mem_union,Finset.mem_inter,outside legal g h,
        not_true_eq_false,↓reduceIte,true_and,false_and,or_false]
    · simp only [phase,m,h,not_true_eq_false,↓reduceIte]
  · apply Finset.sum_congr rfl
    intro x m
    by_cases h : x ∈ interior (upperClosure (P.side (!g)).toFinset)
    · simp only [phase,m,h,project,Finset.mem_union,Finset.mem_inter,outside legal (!g) h,
        not_true_eq_false,↓reduceIte,true_and,false_and,false_or]
    · simp only [phase,m,h,not_true_eq_false,↓reduceIte]

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

local notation "S" => List.toFinset (Inputs.side I (!side))
local notation "V" => List.toFinset (Inputs.side I side)
local notation "T" => List.toFinset (Inputs.side J side)

variable {a b : Finset Point} {limit : ℕ} {u : Publication}

/-- The two survival clauses of Complete suffice, even if one coordinate
belongs to both inputs. -/
theorem Passes.preserves (run : Passes S V T a b limit u) (legal : I.Legal)
    (edit : LegalReplace I side p L) :
    PreservesSelections I J (project S V a b) (project S T u.forward u.reverse) := by
  intro g x before after_ prior inside
  rcases Finset.mem_union.mp prior with ha | hb
  · obtain ⟨m,sel⟩ := Finset.mem_inter.mp ha
    by_cases e : g = side
    · subst g
      rw [← fixed I side p L] at m
      exact (outside edit.result (!side) inside m).elim
    have eq : g = !side := by cases g <;> cases side <;> simp_all
    subst g
    rw [Bool.not_not] at inside
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨m,run.stationary _ m sel inside⟩)
  obtain ⟨m,sel⟩ := Finset.mem_inter.mp hb
  by_cases e : g = side
  · subst g
    have t := List.mem_toFinset.mpr after_
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨t,run.edited _ t sel⟩)
  have eq : g = !side := by cases g <;> cases side <;> simp_all
  subst g
  rw [Bool.not_not] at inside
  exact (outside legal side (interior_mono edit.shrinking inside) m).elim

def count (I K : Inputs) (L : List Point) (old new : Finset Point) :=
  (drops I K L old new false).card + (drops I K L old new true).card

/-- Leave the archive energy on both sides so that a sequence of
publications can use the same reserve, even after a large energy drop. -/
theorem Passes.volume_energy (run : Passes S V T a b limit u) (legal : I.Legal)
    (edit : LegalReplace I side p L) {beforeEnergy fee : ℕ}
    (entry : limit ≤ beforeEnergy + 7 * directional S V a + directional V S b + fee)
    (prev : old = project S V a b) (next : new = project S T u.forward u.reverse) :
    u.raw + u.retired + u.emitted + u.work + 3 * u.energy ≤
      3 * (beforeEnergy + fee) + 960 * L.length + 364 +
        840 * count I J L old new := by
  have phases := run.paid.phases
  have h := run.paid.withRows 1 1
  have x := bank_bound I J L old new (!side)
  have y := bank_bound I J L old new side
  have o := projected_bank legal side a b
  have n := projected_bank edit.result side u.forward u.reverse
  dsimp only at o n
  rw [fixed] at n
  rw [← prev] at o
  rw [← next] at n
  rw [o.1,n.1] at x
  rw [o.2,n.2] at y
  have tags : (drops I J L old new (!side)).card + (drops I J L old new side).card =
      count I J L old new := by cases side <;> simp [count, Nat.add_comm]
  have := run.bands
  omega

theorem Passes.volume (run : Passes S V T a b limit u) (legal : I.Legal)
    (edit : LegalReplace I side p L) {beforeEnergy fee : ℕ}
    (entry : limit ≤ beforeEnergy + 7 * directional S V a + directional V S b + fee)
    (prev : old = project S V a b) (next : new = project S T u.forward u.reverse) :
    u.raw + u.retired + u.emitted + u.work ≤
      3 * (beforeEnergy - u.energy + fee) + 960 * L.length + 364 +
        840 * count I J L old new := by
  have := run.volume_energy legal edit entry prev next
  omega

end DCH.Unified.Merger.MergerCharges
