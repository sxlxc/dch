module

public import DCH.Merger.InitialDirectional
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic

/-! Build the creation rows in chain order. The column, point
and payload projections of the linked tape are the three extensional
arrays used to specify the splitter handles. -/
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

open Cslib.Algorithms.Lean

/-- Read the current and following input records, compute both slopes,
allocate and fill one payload and one link, and continue from the tail.
The charge permits 5 tests/reads, 8 arithmetic operations, 2 allocations
and 6 field writes per vertex. -/
def rows (prev : Option Point) (xs : List Point)
    (valid : ∀ n∈Overlay.records prev xs,n.Valid S) : TimeM ℕ (List (SiteInput S)) :=
  match xs with
  | [] => do
    TimeM.tick 1
    pure []
  | p::tail => do
    TimeM.tick 21
    let cur := Neighbors.siteInput ⟨prev,p,tail.head?⟩ (valid _ List.mem_cons_self)
    let later ← rows (some p) tail (fun v m => valid v (.tail _ m))
    pure (cur::later)

theorem rows_spec (prev : Option Point) (xs : List Point)
    (valid : ∀ n∈Overlay.records prev xs,n.Valid S) :
    (rows prev xs valid).ret=(Overlay.records prev xs).pmap Neighbors.siteInput valid ∧
    (rows prev xs valid).time=21*xs.length+1 := by
  induction xs generalizing prev with
  | nil => exact ⟨rfl,rfl⟩
  | cons p tail ih =>
    have next := ih (some p) (fun v m => valid _ (.tail _ m))
    rw [rows]
    simp only [TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
      Overlay.records,List.pmap_cons,List.length_cons]
    exact ⟨congrArg (_::·) next.1,by omega⟩

def tape (xs : List Point) (chain : xs=UpperChain S) :=
  rows none xs (chain ▸ upper_records S)

theorem tape_spec (xs : List Point) (chain : xs=UpperChain S) :
    let run := tape xs chain
    let table := storedRows xs chain
    let cols := storedColumns xs chain
    run.time=21*xs.length+1 ∧ run.ret.toArray=table.data ∧
    (run.ret.map SiteInput.p).toArray=cols.points ∧
    (run.ret.map (fun r => r.p.1)).toArray=cols.keys.data := by
  subst xs
  have spec := rows_spec none (UpperChain S) (upper_records S)
  dsimp only [tape]
  rw [spec.1,spec.2]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [List.map_pmap,Neighbors.siteInput,List.pmap_eq_map,records_points]
    exact (storedColumns _ rfl).points_eq.symm
  · have points := (storedRows (UpperChain S) rfl).points
    simp only [storedRows,List.toList_toArray] at points
    rw [(storedColumns (UpperChain S) rfl).keys_eq]
    exact congrArg List.toArray ((List.map_map (g:=Prod.fst) (f:=SiteInput.p)
      (l:=(Overlay.records none _).pmap Neighbors.siteInput (upper_records S))).symm.trans
        (congrArg (List.map Prod.fst) points))

end Seeding

end DCH.Merger
