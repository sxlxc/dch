module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Tip
import Mathlib.Tactic

/-! Both owner probes operate directly on the output of beginEdit.
The original registers and every heap row are preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open Probe (TableWidth TableMem Count)
open FrontWire (Source Load)
namespace Tip
variable {y : TableMem} {n : ℕ} {x : Store n 10}

def coord (i : Fin 3) : Fin TableWidth := Fin.castAdd Count (Fin.castAdd R_tp (copyField i))

def setup (m : Fin TableWidth → Fin n) (east : Bool) : Fin 8 → Source n :=
  ![.copy (m (editArg (if east then 127 else 126))), .copy (m (coord 0)), .copy (m (coord 1)),
    .copy (m (coord 2)), .clear, .clear, .clear, .clear]

def one (m : Fin TableWidth → Fin n) (east : Bool) : Routine (n+8) 10 :=
  .seq (Banks.right n 8 4) (FrontWire.fill (setup m east))
    (RegisterMap.program (detector east) (Banks.right n 8))

abbrev Register := Fin 8 → Word
def price := 2*8 + 1 + fee
def check : Routine (TableWidth+8+8) 10 :=
  .seq (Banks.right _ 8 4) ((one id false).bank 8) (one (Fin.castAdd 8) true)
def time := price + 1 + price

theorem one_runs (a : Enclosed w t) (start : y.base.base.base = record t w.a.pivot)
    (m : Fin TableWidth → Fin n) (copy : ∀ i, x.reg (m i) = y.reg i)
    (sub : CertRefine.Seed.Contains w.ext x.heap)
    (east : Bool) (scratch : Register) :
    ∃ ans : Register, (one m east).Runs (x.extend scratch) (x.extend ans) price x.size ∧
      Matches w east (ans 5) := by
  have key : x.reg (m (editArg (if east then 127 else 126))) = .ptr (guard w east).addr := by
    rw [copy]
    change y.base.base.base.reg (recallArg _) = _
    rw [start,record]
    simp only [recallArg,Store.extend,Fin.addCases_left]
    refine (congrFun a.writes.keep _).trans ((w.saved _).trans ?_)
    cases east
    · exact w.west
    exact w.east
  have scalar (i : Fin 3) : x.reg (m (coord i)) = oldFields w.a.pivot i := by
    rw [copy]
    change y.base.base.base.reg (Banks.right (CursorWidth+1) 3 i) = _
    rw [start,record]
    exact Banks.right_reg ..
  have ready : Load x (setup m east) (initial (guard w east).addr w.a.pivot.point) := by
    intro i
    fin_cases i
    · exact key.symm
    · exact (scalar 0).symm
    · exact (scalar 1).symm
    · exact (scalar 2).symm
    all_goals rfl
  obtain ⟨v,go,hp,ans⟩ := detector_runs sub east
  have run := Banks.right_runs (a:=x.reg) go
  rw [hp] at run
  exact ⟨v.reg,(Routine.seq_runs _ (FrontWire.fill_runs ready scratch) run).mono
    le_rfl (max_le le_rfl le_rfl),ans⟩

def Seen (w : Work root I J K G u b flip p xs h f s out) (west east : Register) :=
  ∀ d : Bool, Matches w d ((if d then east else west) 5)

theorem check_runs (a : Enclosed w t) (start : y.base.base.base = record t w.a.pivot)
    (l r : Register) :
    ∃ west east : Register, check.Runs ((y.extend l).extend r) ((y.extend west).extend east)
      time y.size ∧ Seen w west east := by
  have hp : y.heap = t.heap := congrArg Store.heap start
  have sub : CertRefine.Seed.Contains w.ext y.heap := hp.symm ▸ a.includes_ext
  obtain ⟨p,left,lo⟩ := one_runs (x:=y) a start id (fun _ => rfl) sub false l
  obtain ⟨q,right,hi⟩ := one_runs (x:=y.extend p) a start (Fin.castAdd 8)
    (fun i => Banks.left_reg ..) sub true r
  refine ⟨p,q,(Routine.seq_runs _ ((one id false).bank_runs r left) right).mono
    le_rfl (max_le le_rfl le_rfl),?_⟩
  rintro (_|_)
  · exact lo
  exact hi

theorem Seen.collected {west east : Register} (seen : Seen w west east) {cs : List Cut}
    (lo : ∀ i, west 5 = .ptr i → i ∈ cs.map Cut.addr)
    (hi : ∀ i, east 5 = .ptr i → i ∈ cs.map Cut.addr) :
    Collected w cs := by
  intro _ d c mc tip
  have found := ((seen d).2 c.addr).mpr ⟨c,mc,tip,rfl⟩
  cases d
  · exact lo _ found
  exact hi _ found

end Tip
end DCH.Unified.Merger.PhysMergerFinal.Finish
