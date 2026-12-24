module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceArchiveCost

/-! The two creation tapes supply the exact geometric part of the
slab interface, for either choice of edited input. Their construction
pays the same potential used by the operational Replace theorem. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

abbrev Plan (I : Inputs) (d : Bool) (legal : I.Legal) :=
  Seeding.Creation (I.side (!d)) (I.side d) (legal.side_canonical (!d)) (legal.side_canonical d)

structure Archive (I : Inputs) (d : Bool) (legal : I.Legal) where
  plan : Plan I d legal
  low : plan.End
  high : plan.End
  view : plan.Image low high

namespace Archive
variable {legal : I.Legal} (v : Archive I d legal)

def Runs := v.plan.Runs

structure Valid : Prop where
  correct : v.plan.Correct
  index : SlabIndex (I:=I) (d:=d) v.view.front v.view.back
  domain : InteriorDomain S V v.low.point v.high.point
  space : ArchiveSpace.volume v.view.front v.view.back≤12*(N)
  paid : ∀csp,v.plan.work+phi (I:=I) (d:=d) v.view.front v.view.back csp≤
    (476+rate csp)*(1+I.left.length+I.right.length)

variable {v}

theorem correct (run : v.Runs) (check : v.plan.Correct) : v.Valid := by
  have ok := v.view.initial
  obtain ⟨sites,dom⟩ := index (I:=I) (d:=d) ok
  have sum : 1+(I.side (!d)).length+(I.side d).length=1+I.left.length+I.right.length := by
    cases d
    · change 1+I.right.length+I.left.length=_
      omega
    · rfl
  have budget := Seeding.Creation.time run check
  rw [sum] at budget
  refine ⟨check,sites,dom,(ok.space 125).1.trans (Nat.mul_le_mul_left _ (source_count I d)),?_⟩
  intro csp
  rw [Nat.add_mul]
  exact Nat.add_le_add (show v.plan.work≤476*(1+I.left.length+I.right.length) by omega)
    ((cost (I:=I) (d:=d) ok csp).trans (Nat.mul_le_mul_left _ (by omega)))

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃v : Archive I d legal,v.Runs ∧ v.Valid := by
  obtain ⟨gen,dis⟩ := input_geometry I d gp ex
  have good : (Inputs.mk (I.side (!d)) (I.side d)).Legal :=
    ⟨legal.side_canonical (!d),legal.side_canonical d⟩
  obtain ⟨made,run,check⟩ := Seeding.Creation.build good gen dis crossed
  obtain ⟨lo,hi,⟨img⟩⟩ := check.valid
  let v : Archive I d legal := ⟨made,lo,hi,img⟩
  exact ⟨v,run,correct (v:=v) run check⟩

end Archive

end Startup

end DCH.Merger.Physical.PaperReplace
