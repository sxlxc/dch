module

public import DCH.Merger.ReestablishReverseLedger
public import DCH.Merger.ReestablishPayloads
import Mathlib.Tactic

/-! Phase II stores the very payloads produced by its splitter
queries. Separate the time of the rank searches and the refinement
from the energy that remains in the output archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

/-- One receipt per band. The two last indices count the interval
lookups and the tree work, respectively. Neither includes stored energy. -/
inductive SecondTrace (w : EdgeWindows T E) (tab : CandidateTable T) :
    A → {bands : List Bnd} → Opposite (K:=K) tab bands → A → ℕ → ℕ → Prop
  | done (arr : A) : SecondTrace w tab arr .done arr 0 0
  | forward (p q : SiteEnd S T G) {bands : List Bnd} {tail : Opposite (K:=K) tab bands}
      (more : SecondTrace w tab arr tail last k n) :
    SecondTrace w tab arr (.forward p q tail) last k (1+n)
  | backward (arr : A) (e f : X) (a b : Y) (left : a.point=e.point) (right : b.point=f.point)
      (width : e.point.1<f.point.1) (lo : arr.Valid e.point.1) (hi : arr.Valid f.point.1)
      (bs : List Inv) (es : List Ev)
      (log : RecordedEvents w (.equality a) (.equality b) (.fresh (tab.interval arr e.point f.point).handle) es)
      (ordered : EventList w (.equality a) (.equality b) es) (built : log.Production bs work)
      (cells : HeldSites tab (.equality a) (.equality b)) (saved : KeptPayloads tab bs cells)
      {bands : List Bnd} {tail : Opposite (K:=K) tab bands}
      (more : SecondTrace w tab (tab.interval arr e.point f.point).rest tail last k n) :
    SecondTrace w tab arr (.reverse e f a b left right cells tail) last
      ((tab.interval arr e.point f.point).work+k) (work+(es.map (PhaseEvent.work w)).sum+n)

theorem SecondCosts.trace {w : EdgeWindows T E} {arr last : A}
    {F : List Bnd} {out : List (List (CertifiedPiece S T G K))} {m effort : ℕ}
    {run : StoredSecond w tab arr F last out m} (cost : SecondCosts w run effort) :
    ∃(s : Opposite (K:=K) tab F) (n : ℕ),SecondTrace w tab arr s last m n ∧ n+s.energy=effort := by
  induction cost with
  | done => exact ⟨.done,0,.done _,rfl⟩
  | step f t front back ih =>
    obtain ⟨tail,n,more,bank⟩ := ih
    cases front with
    | forward arr p q witness =>
      refine ⟨.forward p q tail,1+n,?_,?_⟩
      · rw [Nat.zero_add]
        exact SecondTrace.forward p q more
      · change 1+n+tail.energy=_
        omega
    | backward arr e f a b el fr width lp rp sites run saved all es recorded ordered built =>
      have frame := CandidateFrame.start tab _ e.point f.point width.le lp rp
      have prior := run.archives tab (by simpa only [SiteEnd.point,PayloadState.fresh,el,fr] using frame)
      obtain ⟨cells,kept,credit⟩ := saved.keep_payloads (fun u v h mem => (prior _ _ _ mem).2)
      have charge := credit.trans (congrArg List.sum (run.open_credits (fun _ => rfl)))
      refine ⟨.reverse e f a b el fr cells tail,_,.backward _ e f a b el fr width lp rp _ _ recorded
        ordered built cells kept more,?_⟩
      change _+(cells.energy+tail.energy)=_
      omega

end DCH.Merger
