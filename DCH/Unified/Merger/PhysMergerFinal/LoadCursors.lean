module
public import DCH.Unified.Merger.PhysMergerFinal.Open
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalkHardware
public import DCH.Unified.Merger.TwoPhaseEngine.FrontCursorVacancy
import Mathlib.Tactic

/-! Recover the queue and search start points from the same execution.
The walk only reads the exterior of the edit. The opening may have
released descriptor cells and allocated a new column tree. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands
open TwoPhaseEngine
open scoped Classical

abbrev Bank := Store 6 10
abbrev CursorWidth := Width + 6
abbrev CursorMem := Store CursorWidth 10

def sources : Fin 6 → FrontWire.Source Width :=
  ![.copy (reg 1), .copy (reg 126), .copy (reg 127), .clear, .clear, .clear]

def loadCursors := FrontWire.fill sources

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
    {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
    (w : Work r I J K G u b flip p xs h f s out)

namespace Work

def sites := w.hist.map Prod.snd
def addresses := w.sites.map SiteData.addr
def bank : Bank :=
  ⟨![front w.addresses,.ptr w.lo.addr,.ptr w.hi.addr,.nil,.nil,.nil],out.heap⟩

theorem heap : out.heap = w.z.heap := congrArg Store.heap w.output

theorem contains : CertRefine.Seed.Contains w.ext out.heap := by
  have caller : Split (w.ext ∪ f) w.ext f := ⟨rfl,w.post.disjoint⟩
  intro i row rd
  rw [w.heap]
  exact included w.patch.eq w.patch.sep _ _ (included w.frame.eq w.frame.sep _ _ (caller.read rd))

theorem address_eq : w.addresses = SpineCore.Extract.ids w.rows := by
  obtain ⟨_,e,_,eq,_,_,_,order,_⟩ := w.ordered.exists
  have ids := order.ids
  rw [Slab.ids,Slab.sites,eq] at ids
  exact ids

theorem distinct : w.addresses.Nodup := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  rw [addresses,sites,order.ids]
  exact e.toSlab.distinct

theorem small : w.sites.length ≤ 24 := by
  have lengths := congrArg List.length w.address_eq
  simp only [addresses,SpineCore.Extract.ids,List.length_map] at lengths
  exact lengths.trans_le w.post.small.2

theorem saved (i : Fin 140) : out.reg (reg i) = w.t.reg (SpineFront.arg i) := by
  refine (congrArg (fun a : Memory => a.reg (reg i)) w.output).trans ?_
  unfold result reg
  exact Banks.left_reg ..

theorem head : out.reg (reg 1) = front w.addresses := by
  rw [w.saved, w.address_eq]
  exact w.post.head

theorem load (scratch : Fin 6 → Word) :
    loadCursors.Runs (out.extend scratch) (out.extend w.bank.reg) 12 out.size := by
  apply FrontWire.fill_runs
  have lo : out.reg (reg 126) = .ptr w.lo.addr := by
    exact (w.saved 126).trans w.west
  have hi : out.reg (reg 127) = .ptr w.hi.addr := by
    exact (w.saved 127).trans w.east
  intro i
  fin_cases i
  · exact w.head.symm
  · exact lo.symm
  · exact hi.symm
  all_goals rfl

/-- At least one stationary site really needs the cursor writes. -/
theorem vacant (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ site ∈ w.sites, field out.heap site.addr 7 = .nil ∧ field out.heap site.addr 8 = .nil := by
  have opened : ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource w.post),
      OpenOrder e.toEngineInput w.v w.y w.hist w.m w.gone := by
    filter_upwards [w.ordered] with τ data
    obtain ⟨e,_,_,_,_,_,order,_⟩ := data
    exact ⟨e,order⟩
  obtain ⟨_,_,order,site,mem⟩ :=
    (OpenOrder.stationary_exists_eventually w.post edit opened).exists
  rw [w.heap]
  exact ⟨site,(collect w.hist).symm.subset (List.mem_append_left _ mem),
    order.null_stationary_cursor w.patch mem⟩

theorem walk {west east : Loc} (left : Cursor.Walk w.ext false 17 w.lo west)
    (right : Cursor.Walk w.ext true 17 w.hi east) :
    ∃ t, Cursor.outward.Runs w.bank t 579 out.size ∧ t.heap = out.heap ∧
      t.reg 0 = front w.addresses ∧ t.reg 1 = .ptr west.addr ∧ t.reg 2 = .ptr east.addr :=
  Cursor.outward_runs (s:=w.bank) rfl rfl (left.mono w.contains) (right.mono w.contains)

end Work
end DCH.Unified.Merger.PhysMergerFinal.Start
