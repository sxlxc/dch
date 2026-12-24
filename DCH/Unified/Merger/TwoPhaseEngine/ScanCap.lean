module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open GuardWindowBridge Schedule
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {x : Data} {h base : Heap} {loc : Point → Loc} {limit : ℕ}
  {js jobs : List (Job S T H)} {done : List SiteData} {input initial : Triple}
  {W : EdgeWindows S (discretize T H)} {events prior : List Event} {fees : List ℕ}
variable {m : ℕ}
open SplitterFast (fastSplitter)

theorem Visit.capacity (seen : Visit x sd τ h loc limit W initial jobs [] prior input js done events fees)
    (init : ScanFrame base initial jobs [] prior) (room : Space m jobs [])
    (cap : peak base m + 9 * probes jobs + 9 ≤ limit) (inc : Seed.Contains h base) :
    ∃ frame budget, ScanFrame frame input js done events ∧ Seed.Contains h frame ∧
      Space budget js [] ∧ peak frame budget + 9 ≤ limit := by
  obtain ⟨frame,ids,grow,extra,live⟩ := seen.frame init
  obtain ⟨bound,storage⟩ := seen.space room
  have size := grow.cardinality
  rw [List.length_append] at size
  have retired := archiveSize (ss:=done) fun z mz =>
    (storage_closed (live.2.1 z mz).suspended.2).ids
  have limit' : occupancy js [] + DisjointCore.slots done ≤ m := by
    simp only [occupancy,DisjointCore.slots,List.length_append,List.map_append,List.sum_append,
      List.append_nil] at bound ⊢
    omega
  have total := Nat.mul_le_mul_left (6+fastSplitter.C) limit'
  rw [Nat.mul_add] at total
  have tree := Nat.mul_le_mul_left fastSplitter.C ((Nat.le_add_right _ _).trans limit')
  refine ⟨frame,occupancy js [],live,fun _ _ rd => grow.keep _ _ (inc _ _ rd),⟨le_rfl,storage⟩,?_⟩
  unfold peak at cap ⊢
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
