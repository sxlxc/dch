module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Flush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

def pins : Fin R_tp ↪ Fin Forward.Device where
  toFun := Forward.pin
  inj' := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=Forward.Device)) e)

def perform : Forward.Hardware :=
  .seq Forward.guard Forward.cell (RegisterMap.program Start.Decode.program pins)

theorem at_load (v : State) (a b : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    RegisterMap.gather pins (Forward.load v a b z r) = v := by
  have e : (Forward.load v a b z r).reg ∘ pins = v.reg := funext fun _ => Forward.get ..
  change Store.mk _ _ = v
  rw [e]
  rfl

theorem run_flush {n : ℕ} {u : State} {a' b' : Contact.Bank} {z' : Forward.Aux}
    {r' : Forward.Scratch} (first : Forward.cell.Runs (Forward.load v a b z r)
      (Forward.load u a' b' z' r') k limit) (last : Start.Decode.program.Runs u t n u.size) :
    ∃ o, perform.Runs (Forward.load v a b z r) o (k+1+n) limit ∧ RegisterMap.gather pins o = t := by
  have go := RegisterMap.runs _ pins (Forward.load u a' b' z' r').reg last
  have e : RegisterMap.store pins (Forward.load u a' b' z' r').reg u =
      Forward.load u a' b' z' r' := by
    simpa only [at_load] using RegisterMap.store_gather pins (Forward.load u a' b' z' r')
  rw [e] at go
  exact ⟨_,(Routine.seq_runs _ first go).mono le_rfl (max_le le_rfl first.output_size),
    RegisterMap.gather_store ..⟩

theorem empty_frame {g f : Heap} (empty : Region g f []) : g = f := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · exact (Refine.projected empty i m).symm
  rw [Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none.mpr (by simp [empty.domain,m])]

theorem empty_events {g f : Heap} (sp : Split g (Emit.eventHeap []) f) : g = f := by
  rw [sp.eq]
  change (∅ : Heap) ∪ f = f
  simp

def price (B selections : ℕ) :=
  6 + Forward.extraRate*(1+B+selections) + 1 + (52*(2*selections+1)+5)

structure Bill (τ : Params) (j : Refine.Job S T H) (W : EdgeWindows S (discretize T H))
    (B total : ℕ) (ys : List SiteData) : Prop where
  trace : ∃ bs es, ∃ (rows : List SiteData) (cost : ℕ) (entries : List (PhaseEvent S T H × Point)),
    CellTrace W j.a j.d j.state bs es ∧ rows.Perm ys ∧
    List.Forall₂ (Refine.Matches τ) bs rows ∧
    Mixed.Segment [j.z] rows (sliceUnits (entries.map measured).sum) es.length cost ∧
    (entries.map Prod.fst : Multiset (PhaseEvent S T H)) = (es : Multiset (PhaseEvent S T H)) ∧ entries.length = es.length ∧
    (∀ p ∈ entries, Forward.Nearest p) ∧ total = cost + price B es.length

end DCH.Unified.Merger.PhysMergerFinal.Border
