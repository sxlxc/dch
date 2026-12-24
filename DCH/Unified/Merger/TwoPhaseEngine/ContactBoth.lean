module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Refine
variable {S T : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S (discretize T H)}
  {x : Data} {sd : Bool} {out : Point → Loc} {w : Loc} {lo hi : ℝ}
  {e g : EdgeEquality S T H}


open MergerBands

def cost (e g : EdgeEquality S T H) (p : Point) :=
  6 + (Cost false e g p + 1 + Cost true e g p)

/-- A single routine searches both ways from the splitter's bracket.
The two banks retain distinct exact queries over the same heap. -/
theorem pair_runs (input : Input x sd f τ S T H out)
    (roof : RoofSite S T (discretize T H) H lo hi)
    (hit : Discovered W lo (w.eval τ).1 hi e g)
    (mw : w ∈ x.lane sd) (found : Wing.Found true T ∅ τ out w s)
    (ptr : bankRegs s 6 = .ptr w.cache) (inc : CertRefine.Seed.Contains f s.heap) (b : Bank) :
    let k := cost e g (w.eval τ)
    ∃ left right : State, pair.Runs (Banks.store s.reg b s.heap) (twin left right) k s.size ∧
      SweepAudit pair (Banks.store s.reg b s.heap) (twin left right) k s.size ∧
      left.heap = s.heap ∧ right.heap = s.heap ∧
      Found x sd f τ false e left ∧ Found x sd f τ true g right := by
  intro k
  obtain ⟨a,prep,copy⟩ := send_runs s b
  obtain ⟨l,one,_,hl,first⟩ := input.locate roof hit mw found ptr inc false
  let u : State := ⟨a,l.heap⟩
  have bank (i : Fin 32) (m : i = 6 ∨ i = 12 ∨ i = 13) : bankRegs u i = bankRegs s i :=
    copy _ m
  have right : Wing.Found true T ∅ τ out w u := by
    obtain ⟨p,q,adj,br,pl,pr⟩ := found
    exact ⟨_,_,adj,br,(bank 13 (by simp)).trans pl,(bank 12 (by simp)).trans pr⟩
  obtain ⟨r,two,_,hr,last⟩ := input.locate roof hit mw right ((bank 6 (by simp)).trans ptr)
    (by change CertRefine.Seed.Contains f l.heap;rw [hl];exact inc) true
  have size : u.size = s.size := congrArg (fun h : Heap => h.keys.card) hl
  rw [size] at two
  have go := Banks.runs (b:=a) (port 27) one two
  have run : pair.Runs (Banks.store s.reg b s.heap) (twin l r) k s.size :=
    (Routine.seq_runs _ prep go).mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl))
  exact ⟨l,r,run,sweep_audit run,hl,hr.trans hl,first,last⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
