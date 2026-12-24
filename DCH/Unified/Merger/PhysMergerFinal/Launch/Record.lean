module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Check
import Mathlib.Tactic

/-! Retain only the four contact registers of a directed scan. Every result is indexed by site position and boundary side in the same order as the flags. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load loadList loadList_runs)

abbrev Words := Count * 4
abbrev BankSize := Width + Words
abbrev Report := Store BankSize 10
abbrev Picture := Fin Words → Word

def index (i : Fin Count) (j : Fin 4) : Fin Words := ⟨i.val*4+j.val,by unfold Words;omega⟩
def cell (j : Fin 4) : Fin 32 := ⟨6+j.val,by omega⟩
def fieldAt (k : Fin Words) : Fin 32 := cell ⟨k.val % 4,by omega⟩
def portion (i : Fin Count) := (List.finRange 4).map (index i)
def source (k : Fin Words) : Source Width := .copy (regAt (fieldAt k))
def extract (v : StoreAt) (k : Fin Words) := bankRegs (readout v) (fieldAt k)

def Holds (vals : Picture) (i : Fin Count) (s : State) :=
  ∀ j : Fin 4, vals (index i j) = bankRegs s (cell j)

def Answer (w : Work root I J K G u b flip p xs h f src out)
    (flags : Flags) (back : Bool) (i : Fin 24) (vals : Picture) :=
  ∀ z, w.sites[i.val]? = some z → z ∈ stream false w.hist → flags (pos back i) = .nil →
    ∃ s n, Scanned w z back s n ∧ Holds vals (pos back i) s

def answers (w : Work root I J K G u b flip p xs h f src out) (flags : Flags) :
    Fin Count → Picture → Prop :=
  Fin.addCases (Answer w flags false) (Answer w flags true)

def batchCode (side : Bool) : Fin Count → Routine Width 10 :=
  Fin.addCases (check side false) (check side true)

def saveWords (i : Fin Count) : Routine BankSize 10 := loadList source (portion i)

theorem portion_eq (i j : Fin Count) (k : Fin 4) : index j k ∈ portion i ↔ j = i := by
  constructor
  · intro m
    obtain ⟨u,_,eq⟩ := List.mem_map.mp m
    have h := congrArg Fin.val eq
    simp only [index] at h
    exact Fin.ext (by omega)
  rintro rfl
  exact List.mem_map.mpr ⟨_,List.mem_finRange k,rfl⟩

def patch (i : Fin Count) (v : StoreAt) (vals : Picture) : Picture :=
  fun j => if j ∈ portion i then extract v j else vals j

theorem saveWords_runs (v : StoreAt) (i : Fin Count) (vals : Picture) :
    (saveWords i).Runs (v.extend vals) (v.extend (patch i v vals)) 8 v.size ∧
      Holds (patch i v vals) i (readout v) ∧
      ∀ s j, j ≠ i → Holds vals j s → Holds (patch i v vals) j s := by
  have src : Load v source (extract v) := fun _ => rfl
  refine ⟨?_,?_,?_⟩
  · have go := loadList_runs src (portion i) vals
    rw [show (portion i).length = 4 by simp [portion]] at go
    exact go
  · intro k
    have eq : fieldAt (index i k) = cell k := by
      unfold fieldAt
      congr 1
      apply Fin.ext
      simp [index,Nat.add_mod]
    simp only [patch,portion_eq,ite_true,extract,eq]
  intro s j ne same k
  simp only [patch,portion_eq,ite_eq_right ne,same k]

theorem answers.preserve {flags : Flags} {vals : Picture} {i j : Fin Count}
    (old : answers w flags j vals) (v : StoreAt) (ne : j ≠ i) :
    answers w flags j (patch i v vals) := by
  revert ne old
  refine Fin.addCases (fun u => ?_) (fun u => ?_) j <;>
    simp only [answers,Fin.addCases_left,Fin.addCases_right]
  all_goals
    intro prev ne z eq mem null
    obtain ⟨s,n,ok,keep⟩ := prev z eq mem null
    exact ⟨s,n,ok,(saveWords_runs v i vals).2.2 s _ ne keep⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
