module

public import DCH.Unified.Merger.GuardWindow.Certified
public import DCH.Merger.Machine.BridgeExpense
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open BridgeCode MergerCharges BypassTable Queue

abbrev Edge := Point × Point
variable {qs : List Ticket} {rs : List SearchResult} {I : Inputs} {side : Bool}
    {v : SpliceView} {L : List Point} {damage : Damage}
local notation "J" => I.replace side v.old L

open SymbolicBridgeSearch

/-- Only the branching decisions must agree. The perturbed coordinates
need not be equal to the native coordinates at any parameter. -/
structure Model (q : Update.Query) (w : ExecutedSearch) : Prop where
  lenA : w.A.length = q.A.length
  lenB : w.B.length = q.B.length
  test : ∀ i < q.A.length, ∀ j < q.B.length,
    (directionSym (q.A.node i) (q.B.node j) q.z).step =
      (DCH.Merger.direction (w.A.node i) (w.B.node j) w.z).step
  jump : w.jumps = q.jump
  start : w.start = q.start

theorem Model.same {q : Ticket} {w : ExecutedSearch} {r}
    (model : Model q.query w) (hit : Sound q r) : w.result = r := by
  obtain ⟨_,hit⟩ := hit
  have agree (fuel : ℕ) (st : SearchPosition) (ok : st.Valid w.A.length w.B.length w.gi w.gj) :
      symBridgeLoop q.query.A q.query.B q.query.z w.jumps fuel st =
      bridgeLoop w.A w.B w.z w.jumps fuel st := by
    induction fuel generalizing st with
    | zero => rfl
    | succ n ih =>
      have i := ok.1.2.trans_le ok.2.2.1
      have j := ok.2.2.2.1.2.trans_le ok.2.2.2.2.2
      rw [model.lenA] at i
      rw [model.lenB] at j
      rw [symBridgeLoop,bridgeLoop,model.test _ i _ j]
      cases e : (DCH.Merger.direction (w.A.node st.left.atIndex)
          (w.B.node st.right.atIndex) w.z).step with
      | none => rfl
      | some pair =>
        obtain ⟨g,f⟩ := pair
        have step := search_step_towards w.A w.B w.left w.right w.goal ok e
        dsimp only
        rw [ih _ (st.move_spec ok g f w.jumps step).1]
  have same := (agree (w.start.size+1) w.start w.valid).trans w.result_spec.1
  rw [model.jump,model.start,hit.loop] at same
  exact (Option.some.inj same).symm

structure Family (I : Inputs) (side : Bool) (v : SpliceView) (L : List Point)
    (damage : Damage) (qs : List Ticket) where
  pre : List Point
  post : List Point
  view : v.Valid (I.side side).toFinset ((I.replace side v.old L).side side).toFinset
  gone : v.old ∉ (I.replace side v.old L).points
  cut : I.visible = pre ++ v.old :: post
  packet : SeedPacket (I.side side).toFinset (I.side (!side)).toFinset v.old
  table : Bool → List Saved
  keys : ∀ g, savedPairs (table g) = packet.pairs v side g
  edge : Ticket → Edge
  run : Edge → ExecutedSearch
  distinct : (qs.map edge).Nodup
  matchQ : ∀ q ∈ qs, Model q.query (run (edge q))
  finish : ∀ e ∈ qs.map edge, (run e).finish = e
  adjacent : ∀ e ∈ qs.map edge, Adjacent (upperVertices (I.replace side v.old L).points) e.1 e.2
  target : ∀ e ∈ qs.map edge, e.2 ∈ editedEnds I (I.replace side v.old L) post
  origin : ∀ e ∈ qs.map edge, Launched (I.replace side v.old L) table (run e)
  used : ∀ e ∈ qs.map edge, (run e).UsesTable damage.pairs

theorem lengths {base h pool} {edge : Ticket → Edge} {run : Edge → ExecutedSearch}
    (ts : Tape h base pool qs) (hits : List.Forall₂ Sound qs rs)
    (nd : (qs.map edge).Nodup) (model : ∀ q ∈ qs, Model q.query (run (edge q))) :
    (departures qs rs).length = ∑ e ∈ (qs.map edge).toFinset, (run e).departed.length := by
  induction hits with
  | nil => simp [departures]
  | @cons x r qs rs hit _ ih =>
    obtain ⟨_,tail⟩ := ts
    obtain ⟨ne,nodup⟩ := List.nodup_cons.mp nd
    have eq := (model x List.mem_cons_self).same hit
    have len : (run (edge x)).departed.length = r.departures.length := by
      rw [← eq,ExecutedSearch.departed,List.length_map]
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert (by simpa using ne),len,
      ← ih tail nodup (fun q m => model q (.tail _ m))]
    simp [departures]

end Billing

end DCH.Unified.Merger.GuardWindowBridge
