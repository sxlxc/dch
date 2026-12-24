module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceTurnReturn

/-! Fund the full Replace potential at creation. In particular,
the bridge directory credits count rays on both input chains, and the
column and archive accounts are charged with their publication factors. -/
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

theorem index (ok : Exchange.Ready s r) :
    SlabIndex (I:=I) (d:=d) s r ∧ InteriorDomain S V a.point b.point := by
  obtain ⟨e,f,x,y,rfl,rfl,w,range,_⟩ := ok.boundaries
  exact ⟨⟨w.back,ok.forward,ok.reverse,range,
    s.reverse_markers r w.forward w.front w.back (fun z m => (w.domains z m).1)⟩,w.domains⟩

def rays := RayScan.unit false+RayScan.unit true

variable (I) in
theorem ray_bound : rayPotential I≤rays*(N) := by
  have h (g l : Bool) : storedCredit I g l≤RayScan.unit l*(I.side g).length := by
    rw [storedCredit,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (RayScan.credit_bound I g l)
  simp only [rayPotential,totalCredit,allRays,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  refine (Nat.add_le_add (h false false) (Nat.add_le_add (h false true)
    (Nat.add_le_add (h true false) (h true true)))).trans_eq ?_
  change RayScan.unit false*I.left.length+(RayScan.unit true*I.left.length+
    (RayScan.unit false*I.right.length+RayScan.unit true*I.right.length))=_
  rw [rays,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.add_assoc]

def bridgeRate (csp : ℕ) := (csp+3)*potentialScale+rays
def archival (csp : ℕ) := 68+7*(csp+3)
def baseRate (csp : ℕ) := bridgeRate csp+(slabScale+1)*(214*archival csp)+58*3
def pairedRate (csp : ℕ) := baseRate csp+428*archival csp+(372800*214)*archival csp+46400*3

variable (I) in
theorem repair_bound (sel : Finset Point) (csp : ℕ) :
    repairPotential I sel csp≤bridgeRate csp*(N) := by
  have size := Nat.add_le_add (List.toFinset_card_le I.left) (List.toFinset_card_le I.right)
  have credit := (certificatePotential_le _ _ sel sel csp).trans (Nat.mul_le_mul_right _ size)
  rw [bridgeRate,Nat.add_mul,Nat.mul_comm _ (N),←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ credit) (ray_bound I)

def reserve (s : Sites tab a b) (r : Opposite (K:=K) other s.bands) (csp : ℕ) :=
  archivePotential S V s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp

def paired (s : Sites tab a b) (r : Opposite (K:=K) other s.bands) (csp : ℕ) :=
  pairedPotential I d s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp

theorem reserve_bound (ok : Exchange.Ready s r) (csp : ℕ) :
    reserve (I:=I) (d:=d) s r csp≤archival csp*(N) :=
  (ok.space csp).2.trans (Nat.mul_le_mul_left _ (source_count I d))

theorem paired_bound (ok : Exchange.Ready s r) (csp : ℕ) :
    paired (I:=I) (d:=d) s r csp≤pairedRate csp*(N) := by
  have arc := reserve_bound (I:=I) (d:=d) ok csp
  have col : columnPotential S V ≤ 3*(N) := by
    rw [Nat.mul_comm]
    exact (certificatePotential_le _ _ _ _ _).trans (Nat.mul_le_mul_right _ (source_count I d))
  rw [pairedRate,Nat.add_mul,Nat.add_mul,Nat.add_mul,baseRate,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc (slabScale+1),Nat.mul_assoc 214,Nat.mul_assoc 58,Nat.mul_assoc 428,
    Nat.mul_assoc (372800*214),Nat.mul_assoc 46400]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (repair_bound I _ csp)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ arc))) (Nat.mul_le_mul_left _ col))
    (Nat.mul_le_mul_left _ arc)) (Nat.mul_le_mul_left _ arc)) (Nat.mul_le_mul_left _ col)

end Startup

end DCH.Merger.Physical.PaperReplace
