module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Begin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Remember
import Mathlib.Tactic

/-! Save a bounded amount of information from the original queue before any site can be released. The three remembered hull pointers are protected. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Start.Probe (TableWidth TableMem)
structure Observer (P : Invariant) {N : ℕ} (save : Fin 3 ↪ Fin N) where
  time : ℕ
  early : ∀ {R}, (Fin N ↪ Fin R) → Routine (TableWidth+R) 10
  read : ∀ {R}, (Fin N ↪ Fin R) → Routine (TableWidth+R) 10
  saved : ∀ {root I J K G u b flip p xs h f src out},
    Start.Work root I J K G u b flip p xs h f src out → (Fin N → Word) → Prop
  runs : ∀ {R} (e : Fin N ↪ Fin R)
    {root I J K G u b flip p xs h f src out D k} {s t : TableMem}
    {job : Start.Work root I J K G u b flip p xs h f src out},
    (P.holds job.x I K ∧ AtView D root I K u k h job.x p) → PerturbedEdit I K b p xs J G flip →
    Start.Built job → Split s.heap h f → s.reg (Start.editArg 0) = .ptr (u p) →
    Start.frontSnapshot t = job.t → ∀ a : Fin R → Word,
    ∃ v z n m, (early e).Runs (s.extend a) (s.extend v) n s.size ∧
      (read e).Runs (t.extend v) (t.extend z) m t.size ∧ n + 1 + m ≤ time ∧
      (∀ j, z (e (save j)) = a (e (save j))) ∧ saved job (z ∘ e)

namespace Observer
variable {P : Invariant} {N T : ℕ} {save : Fin 3 ↪ Fin N}

def empty (P : Invariant) (save : Fin 3 ↪ Fin N) : Observer P save where
  time := 1
  early _ := .skip _ _
  read _ := .skip _ _
  saved _ _ := True
  runs := by
    intro R f root I J K G u b flip p xs h g src out D k s t job ready edit built _ _ front a
    exact ⟨a,a,_,_,Routine.skip_runs _,Routine.skip_runs _,le_rfl,fun _ => rfl,trivial⟩

def lift (v : Observer P save) (e : Fin N ↪ Fin T) : Observer P (save.trans e) where
  time := v.time
  early f := v.early (e.trans f)
  read f := v.read (e.trans f)
  saved job z := v.saved job (z ∘ e)
  runs := by
    intro R f root I J K G u b flip p xs h g src out D k s t job ready edit built sp ptr front a
    exact v.runs (e.trans f) ready edit built sp ptr front a

def program (v : Observer P save) (flip b : Bool) :=
  let r := Fin.castAdd N (Start.editArg 19)
  Routine.seq r (v.early (.refl _))
    (((Start.beforeRelease flip b).bank N).insert r (v.read (.refl _)))

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
  {s y t : TableMem} {work peak k : ℕ} {D : Directory} {a : Fin N → Word}

theorem run (v : Observer P save)
    (tr : Checkpoint.Trace (Start.beforeRelease flip b) s y t work peak)
    (ready : (P.holds job.x I K ∧ AtView D root I K u k h job.x p)) (edit : PerturbedEdit I K b p xs J G flip)
    (built : Start.Built job) (sp : Split s.heap h f)
    (ptr : s.reg (Start.editArg 0) = .ptr (u p)) (front : Start.frontSnapshot y = job.t)
    (prior : Remembered h (u p) root (a ∘ save)) :
    ∃ z, (v.program flip b).Runs (s.extend a) (t.extend z) (work+1+v.time) peak ∧
      Remembered h (u p) root (z ∘ save) ∧ v.saved job z := by
  obtain ⟨mid,z,n,m,begin_,go,time,keep,got⟩ := v.runs (.refl _) ready edit built sp ptr front a
  have eq : z ∘ save = a ∘ save := funext keep
  let i := Fin.castAdd N (Start.editArg 19)
  have whole := Routine.seq_runs i begin_ (tr.insert i go)
  exact ⟨z,whole.mono (by omega) (max_le (tr.insert i go).input_size le_rfl),eq.symm ▸ prior,got⟩

end Observer

end DCH.Unified.Merger.PhysMergerFinal.Finish
