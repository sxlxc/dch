module

public import DCH.Merger.Machine.ScanPivotJoinSwitch
import Mathlib.Tactic

/-! Distribute a single exchange payment over any subset of newly activated slots. Unvisited slots retain their whole budget. The induction describes the proof of the frame and performs no list walk in Replace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut}
  {heap : Storage} {loc : Point → ℕ} {xs : List ℕ} {tab : CandidateTable S}


inductive SlotTask (tab : CandidateTable S) (T : Finset Point) (G : Finset Shortcut) :
    Exchange.Record tab T G → ℕ → Type
  | leave (r) : SlotTask tab T G r 0
  | query {p q : PointCertificate S T G} {read : ℝ → SiteInput S} {s : GapState read p q}
      {sep full rows frame keys}
      (j : SplitterJoin.Closed s.keys) (mode : s.splitter=.joined j)
      {U : Finset Point} {w : EdgeWindows S U} {es : List (PhaseEvent S T G)}
      {bands : List (StoredBand S T G)} {n : ℕ}
      (log : RecordedEvents w (.selected p) (.selected q)
        (s.activate (tab:=tab) sep full rows frame keys).saved es)
      (events : log.Output bands n) :
      SlotTask tab T G ⟨.selected p,.selected q,.joined p q read s sep full rows frame keys⟩ n

variable {rs qs : List (Exchange.Record tab T G)} {r : Exchange.Record tab T G} {n m : ℕ}

def Delivery (heap : Storage) (loc : Point → ℕ) (xs : List ℕ)
    (request : SlotTask tab T G r n) (k u : ℕ) : Prop :=
  match request with
  | .leave r => k=0 ∧ u=64*bill r.handle
  | @SlotTask.query _ _ _ _ _ _ _ s sep full rows frame keys j _ _ _ _ bands time log _ =>
    let ys := segmentOf xs full
    let start := mount ys j.blocks.left.size j.stop true (numericToken (s.activate (tab:=tab) sep full rows frame keys).saved)
    Visit heap loc ys start j.blocks.left.size j.stop log bands time k u

private theorem billed {l u : SiteEnd S T G} {c : HeldCell tab l u}
    (h : Attached heap loc xs c m) : m=64*bill c := by
  cases h with
  | payload => rfl
  | fresh f => change _=64*pending _;rw [f]
  | gap j eq =>
    simp only [bill,eq,pending]
    rw [j.stop_ok,Nat.add_sub_cancel_left]

theorem delivered (h : Attached heap loc xs r.handle m) (task : SlotTask tab T G r n) :
    ∃k u,Delivery heap loc xs task k u ∧ k+u≤m+80*n := by
  cases task with
  | leave r =>
    have exact_ := billed h
    exact ⟨0,64*bill r.handle,⟨rfl,rfl⟩,by omega⟩
  | query j mode log events =>
    obtain ⟨win,ready,rfl⟩ := retrieve h mode
    exact visit (log:=log) events win ready

inductive Batch (tab : CandidateTable S) (T : Finset Point) (G : Finset Shortcut) :
    List (Exchange.Record tab T G) → ℕ → Type
  | nil : Batch tab T G [] 0
  | cons {z zs t u} (one : SlotTask tab T G z t) (tail : Batch tab T G zs u) :
    Batch tab T G (z::zs) (t+u)

def Filled (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) {rs : List (Exchange.Record tab T G)} {n : ℕ} (batch : Batch tab T G rs n) (k u : ℕ) :
    Prop :=
  match batch with
  | .nil => k=0 ∧ u=0
  | .cons one tail =>
    ∃a b c d,Delivery heap loc xs one a b ∧ Filled heap loc xs tail c d ∧ k=a+c ∧ u=b+d

theorem fill (post_ : Posting heap loc xs tab rs qs m) (batch : Batch tab T G rs n) :
    ∃k u,Filled heap loc xs batch k u ∧ 32*k+32*u≤32*m+6000*n := by
  induction batch generalizing qs m with
  | nil =>
    cases post_
    exact ⟨0,0,⟨rfl,rfl⟩,by omega⟩
  | cons one _ ih =>
    cases post_ with
    | cons h tail =>
      obtain ⟨_,_,run,fee⟩ := delivered h one
      obtain ⟨_,_,rest,price⟩ := ih tail
      exact ⟨_,_,⟨_,_,_,_,run,rest,rfl,rfl⟩,by omega⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
