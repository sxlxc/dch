module
public import DCH.Unified.Merger.PhysMergerFinal.LoadCursors
public import DCH.Unified.Merger.TwoPhaseEngine.Stamp
import Mathlib.Tactic

/-! Initialize the open worklist's two cursor fields using only stored
pointers. All six temporary registers are initialized by the routine. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

def place := Routine.seq 5 Cursor.outward stamp
def setCursors : Routine CursorWidth 10 :=
  .seq (Banks.right Width 6 5) loadCursors (RegisterMap.program place (Banks.right Width 6))

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
    {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
    (w : Work r I J K G u b flip p xs h f s out)

structure Written (west east : Loc) (t : CursorMem) : Prop where
  keep : t.base.reg = out.reg
  stamped : Stamped out.heap t.heap w.addresses (.ptr west.addr) (.ptr east.addr)
  queue : Worklist t.heap w.sites

variable {west east : Loc} {t : CursorMem}

theorem Written.cursors (ok : Written w west east t) {z : SiteData} (mem : z ∈ w.sites) :
    field t.heap z.addr 7 = .ptr west.addr ∧ field t.heap z.addr 8 = .ptr east.addr :=
  ok.stamped.fields _ (List.mem_map_of_mem mem)

theorem Work.place_runs (left : Cursor.Walk w.ext false 17 w.lo west)
    (right : Cursor.Walk w.ext true 17 w.hi east) :
    ∃ y, place.Runs w.bank y 751 out.size ∧
      Stamped out.heap y.heap w.addresses (.ptr west.addr) (.ptr east.addr) ∧
      Worklist y.heap w.sites := by
  obtain ⟨t,walk,hp,head,a,d⟩ := w.walk left right
  have queue : Worklist t.heap w.sites := by rw [hp,w.heap];exact w.queue
  obtain ⟨y,go,log,work⟩ := stamp_runs head a d queue w.distinct w.small
  rw [hp] at log
  exact ⟨y,(Routine.seq_runs 5 walk go).mono le_rfl (max_le le_rfl walk.output_size),log,work⟩

theorem Work.setCursors_runs (left : Cursor.Walk w.ext false 17 w.lo west)
    (right : Cursor.Walk w.ext true 17 w.hi east) (extra : Fin 6 → Word) :
    ∃ t, setCursors.Runs (out.extend extra) t 764 out.size ∧ Written w west east t := by
  obtain ⟨y,placeRun,log,queue⟩ := w.place_runs left right
  have load := w.load extra
  have finish := Banks.right_runs (a:=out.reg) (b:=w.bank.reg) (h:=out.heap) placeRun
  have run := (Routine.seq_runs (Banks.right Width 6 5) load finish).mono le_rfl
    (max_le le_rfl le_rfl)
  refine ⟨_,run,?_,log,queue⟩
  exact funext (Banks.left_reg out.reg y.reg y.heap)

end DCH.Unified.Merger.PhysMergerFinal.Start
