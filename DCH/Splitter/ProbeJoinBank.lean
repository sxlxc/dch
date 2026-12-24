module

public import DCH.Splitter.ProbeJoinRelease
public import DCH.Merger.ExchangeReady
import Mathlib.Tactic

/-! Activation converts the untransferred deque length into a budget at the level of one record, then the full exchanged archive. Unchanged numeric handles release nothing. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Overlay Historical Exchange

def pending {xs : List ℝ} : Closed ℝ xs → ℕ
  | .joined j => j.blocks.fresh.length
  | .tree .. | .empty .. => 0

theorem unspent {xs : List ℝ} (s : Closed ℝ xs) :
    SplitArray.potential xs.length+pending s ≤
      joinedAnswerCredit (.pause s)+searchSpent (cursorOf s).moves := by
  cases s with
  | joined j => exact join_credit j
  | tree b ne st => exact cursor_credit _
  | empty e => exact cursor_credit _

variable {S T : Finset Point} {K G : Finset Shortcut} {table : CandidateTable T}
  {other : CandidateTable S}
local notation "End" => SiteEnd T S K

def bill {p q : End} : HeldCell table p q → ℕ
  | .joined _ _ _ s .. => pending s.splitter
  | .payload _ => 0

theorem activate {p q : End} (c : HeldCell table p q) :
    c.active.cell.energy+bill c ≤ c.energy := by
  cases c with
  | payload => exact le_rfl
  | joined p q read s sep full rows frame keys =>
    have eq := GapState.same_size s keys
    have saved := (searchCast_spec eq s.splitter.colors (cursorOf s.splitter)).2.2
    change (sliceCredit full-searchSpent (searchCast eq s.splitter.colors
      (cursorOf s.splitter)).2.moves)+pending s.splitter ≤
        joinedAnswerCredit (.pause s.splitter)+4*full.size+4
    have base := closedCredit_add full (searchCast eq s.splitter.colors (cursorOf s.splitter)).2
    unfold closedCredit at base
    rw [saved] at base ⊢
    have fee := unspent s.splitter
    rw [←congrArg SplitArray.potential eq] at fee
    unfold sliceCredit Slice.credit at base ⊢
    omega

def due (cells : List (Exchange.Record table S K)) :=
  (cells.map (fun c => bill c.handle)).sum

theorem projected (cells : List (Exchange.Record table S K)) :
    Exchange.credit (cells.map Record.active)+due cells≤Exchange.credit cells := by
  induction cells with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [Exchange.credit,due,List.map_cons,List.sum_cons] at ih ⊢
    have pay : x.active.handle.energy+bill x.handle≤x.handle.energy := activate x.handle
    omega

theorem exchange {a b : SiteEnd S T G} {x y : End}
    {s : Sites other a b} {r : Opposite (K:=K) table s.bands}
    {u : Sites table x y} {v : Opposite (K:=G) other u.bands}
    (same : Swapped s r u v) :
    u.energy+due (outside r)≤r.energy := by
  rw [←credit_inside,same.forward,←credit_outside]
  exact projected _

end DCH.OracleArray.ProbeTree.Junction
