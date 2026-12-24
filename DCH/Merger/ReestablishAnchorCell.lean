module

public import DCH.Merger.ReestablishAnchorResume
import Mathlib.Tactic

/-! A changed selected anchor can abut either kind of retained reverse
cell. Resume its actual special handle when present. An ordinary numeric
cell retains its cursor, and a tree-backed gap can start the numeric
cursor with its full size credit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {v : SpliceView} {l r : Point} {d : Bool}
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "Xc" => EdgeEquality V S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

variable {source : CandidateTable V}

/-- Constant-time access to the old state. A plain tree has not spent
any of the numeric cursor credit. A suspended join must be resumed. -/
inductive NumericInput (v : SpliceView) (d : Bool) (tab : CandidateTable T) :
    {a b : Old} → HeldCell source a b → Slice (SiteInput T) → PayloadState T → Prop
  | cached {a b} (arc : Archived source a b) {start}
      (reuse : ReusesSearch a b arc.saved (ReverseWing.rebase (v:=v) (d:=d) tab arc.saved.rows) start) :
      NumericInput v d tab (.payload arc) (ReverseWing.rebase (v:=v) (d:=d) tab arc.saved.rows) start
  | plain {a b read sep prev shape frame} (s : GapState read a b) {keys}
      (regular : ¬∃ closed, s.splitter=.joined closed)
      (arc : Archived source (.selected a) (.selected b)) (same : arc.saved.rows=prev)
      (fresh : arc.saved.state=State.start arc.saved.old) {start}
      (reuse : ReusesSearch (.selected a) (.selected b) arc.saved
        (ReverseWing.rebase (v:=v) (d:=d) tab arc.saved.rows) start) :
      NumericInput v d tab (.joined a b read s sep prev shape frame keys)
        (ReverseWing.rebase (v:=v) (d:=d) tab arc.saved.rows) start

inductive AnchorAction (v : SpliceView) (d : Bool) (tab : CandidateTable T) :
    {a b : Old} → HeldCell source a b → (p q : New) → HeldSites tab p q → ℕ → List (PhaseEvent T S K) → Prop
  | numeric {a b cell p q full} (log : AnchorLog tab p q full)
      (src : NumericInput v d tab (source:=source) (a:=a) (b:=b) cell full log.query.start) :
      AnchorAction v d tab cell p q log.ready log.work log.events
  | resumed {a b read sep prev shape frame} (s : GapState read a b) {keys}
      {closed : SplitterJoin.Closed s.keys} (exact_ : s.splitter=.joined closed)
      {p q} (job : GapResume closed p q tab (ReverseWing.rebase (v:=v) (d:=d) tab prev)) (log : JoinedLog tab p q)
      (ran : JoinTrace closed p q job.read tab (ReverseWing.rebase (v:=v) (d:=d) tab prev) log.ready log.work log.events) :
      AnchorAction v d tab (.joined a b read s sep prev shape frame keys)
        (.selected p) (.selected q) log.ready log.work log.events

private theorem ordinary_reserve {xs : List ℝ} (s : Closed ℝ xs) (n : ℕ) (size : xs.length=n)
    (regular : ¬∃ closed, s=.joined closed) : SplitArray.potential n=joinedAnswerCredit (.pause s) := by
  cases s with
  | empty same => simp only [same,List.length_nil] at size; subst n; rfl
  | tree b _ _ => exact congrArg SplitArray.potential (b.size_ok.trans size).symm
  | joined j => exact (regular ⟨j,rfl⟩).elim

theorem ReverseWing.adjust_cell {p q : Old} {p' q' : New} (w : ReverseWing v V T l r d)
    (hp : OnWing (d:=d) (l:=l) (r:=r) p.point.1) (hq : OnWing (d:=d) (l:=l) (r:=r) q.point.1)
    (u : SameSourceEnd p p') (z : SameSourceEnd q q') {tab : CandidateTable V} (cell : HeldCell tab p q) (rows : CandidateTable T)
    (old : RoofSite V S D K p.point.1 q.point.1) (model : RoofSite T S D K p'.point.1 q'.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    ∃ (result : HeldSites rows p' q') (work : ℕ) (events : List (PhaseEvent T S K)),
      AnchorAction v d rows cell p' q' result work events ∧
      closedColumns (UpperChain D) p'.point.1 q'.point.1≤16 ∧ EventList W p' q' events ∧ PhaseEvent.selections events⊆result.origins ∧
      ∀ (new : Finset Point) (csp : ℕ), result.origins⊆new → 37≤csp →
      let sel := PhaseEvent.selections events
      work+result.energy+(events.map (PhaseEvent.work W)).sum ≤ cell.energy+49+
        ∑ a∈sel∩V, ((phase V S (Q.image PointCertificate.origin) a).credit csp-(phase T S new a).credit csp) := by
  cases cell with
  | payload arc =>
    obtain ⟨log,reuse,work⟩ := w.paid_anchor hp hq u z arc rows old model gp dis formerCuts cuts shrunk pi qi apart spaced
    have bound := anchor_columns arc old gp dis formerCuts cuts pi qi apart spaced (congrArg Prod.fst u.point).le (congrArg Prod.fst z.point).ge
    refine ⟨log.ready,log.work,log.events,.numeric log (.cached arc reuse),bound,log.ordered,log.kept,?_⟩
    intro new csp keep large
    have paid := work new csp keep large
    change _≤arc.cell.energy+49+_
    dsimp only at paid ⊢
    omega
  | joined p q read s sep prev shape frame keys =>
    cases u with | selected _ p' pp =>
    cases z with | selected _ q' qq =>
    have width := p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1)
    obtain ⟨arc,origin,initialized,energy⟩ := gap_archive s sep prev shape frame
    have bound := anchor_columns arc old gp dis formerCuts cuts pi qi apart spaced (congrArg Prod.fst pp).le (congrArg Prod.fst qq).ge
    by_cases joined : ∃ closed, s.splitter=.joined closed
    · obtain ⟨closed,exact_⟩ := joined
      obtain ⟨job⟩ := w.resume_gap hp hq pp qq s closed exact_ sep prev shape frame keys rows old model gp dis cuts shrunk
      have sep' := (inner_replace_extents p p' pp shrunk).2.trans_lt (sep.trans_le (inner_replace_extents q q' qq shrunk).1)
      obtain ⟨log,ran,_,work⟩ := job.account.store sep' model job.rows job.frame job.keys
      refine ⟨log.ready,log.work,log.events,.resumed s exact_ job log ran,bound,log.ordered,log.kept,?_⟩
      intro new csp keep large
      have count := anchor_columns arc old gp dis formerCuts cuts pi qi apart spaced ((congrArg Prod.fst pp).trans_le p'.origin_mem.2) (q'.origin_mem.1.trans_eq (congrArg Prod.fst qq).symm)
      have bank := EventList.anchor_bank w hp hq (.selected p p' pp) (.selected q q' qq) arc log.ordered log.ready log.kept model pi qi apart new keep csp
      have size := (w.rebase_closed prev shape frame hp hq width.le rows).2.2.2
      have number := log.selection_count model
      have no := (log.no_reversal model).1
      have visits : (UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord log.events z))=0 := by simp [no]
      rw [visits,size] at work
      have le := Nat.mul_le_mul_right (PhaseEvent.selections log.events).card large
      change _≤joinedAnswerCredit (.pause s.splitter)+4*prev.size+4+49+_
      rw [exact_]
      dsimp only [joinedAnswerCredit] at work ⊢
      dsimp only at bank
      omega
    · have size : s.keys.length=prev.size := by simpa using congrArg List.length keys
      have reserve := ordinary_reserve s.splitter _ size joined
      obtain ⟨log,reuse,work⟩ := w.paid_anchor hp hq (.selected p p' pp) (.selected q q' qq) arc rows old model gp dis formerCuts cuts shrunk pi qi apart spaced
      refine ⟨log.ready,log.work,log.events,.numeric log (.plain s joined arc origin initialized reuse),bound,log.ordered,log.kept,?_⟩
      intro new csp keep large
      have paid := work new csp keep large
      rw [energy] at paid
      change _≤joinedAnswerCredit (.pause s.splitter)+4*prev.size+4+49+_
      dsimp only [sliceCredit,Slice.credit] at paid
      rw [reserve] at paid
      omega

end DCH.Merger.Historical
