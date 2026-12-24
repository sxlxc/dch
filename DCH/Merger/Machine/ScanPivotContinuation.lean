module

public import DCH.Merger.Machine.ScanPivotSharedRun
public import DCH.Splitter.ProbeSaved
public import DCH.Splitter.ProbePhysical
import Mathlib.Tactic

/-! A suspension retains the level-linked position and just the previous geometric tests needed for deterministic replay. Its old array state occurs only in the representation proof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value



namespace Shared
open OracleArray.ProbeTree.Interval
local notation "IAnswer" => OracleArray.ProbeTree.Interval.Answer
local notation "ask" => OracleArray.ProbeTree.Interval.query
variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}
  {load : ι → Candidate S} {f : PayloadQuery s p q}


namespace Exact
open OracleArray.ProbeTree.Replay


abbrev History (s : PayloadState S) := ProbeTree.Replay.Saved (sl:=s.rows) s.state

def energy : Task L s → ℕ
  | .empty _ => reserve 0
  | .live _ z => z.energy

@[simp] theorem start_price (e : Open L sl) : energy e.start=reserve sl.size := by
  cases e with
  | empty z => exact congrArg reserve z.symm
  | live _ _ => rfl

/-- The oracle in the search specification is interpreted only at the
endpoint or separator where the test is made. -/
def oracle (v : Window L sl) (c : ProtectedColoring sl.size) : Bits :=
  (v.span.pad c).inspect

theorem reads (v : Window L sl) (idx : Indexed route L load sl)
    (test : SiteInput S → Bool × Bool) (c : ProtectedColoring sl.size)
    (real : sl.Realizes test c) (leaf : ι) (level : L.height leaf=0)
    (inside : sl.first≤L.start leaf ∧ L.start leaf<sl.past) :
    ProbeTree.Item.inspect test (load leaf)=oracle v c (L.start leaf+1) := by
  let j := L.start leaf-sl.first
  have eq : L.start leaf=sl.first+j := by unfold j;omega
  have bound : j<sl.size := by unfold j Slice.size;omega
  rw [idx leaf level j bound eq,ProbeTree.Item.inspect]
  refine (real j bound).trans ?_
  apply Prod.ext
  · change decide (j+1≤c.redEnd.val)=decide (L.start leaf+1≤sl.first+c.redEnd.val)
    simp only [decide_eq_decide];omega
  · change decide (c.beforeBlue.val<j+1)=decide (sl.first+c.beforeBlue.val<L.start leaf+1)
    simp only [decide_eq_decide];omega

def access (load : ι → Candidate S) (test : SiteInput S → Bool × Bool) (u : ι) :=
  ProbeTree.Item.inspect test (load u)

def dispatch (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S)
    (v : Window L s.rows) (z : Closed v.span s.old) (h : History s) (f : PayloadQuery s p q) :=
  physical ports z f.change (access load h.test) (access load (fun x => x.test p.redExit q.blueExit))

theorem actual (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows)
    (v : Window L s.rows) (z : Closed v.span s.old) (h : History s) (f : PayloadQuery s p q) :
    dispatch ports load v z h f=ProbeTree.Interval.select z f.change (oracle v s.old) (oracle v f.colors) :=
  physical_eq keys ports z f.change
    (fun x level l r => reads v idx h.test s.old h.realizes x level ⟨l,r⟩)
    (fun x level l r => reads v idx _ f.colors f.bits x level ⟨l,r⟩)

def Stopped (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S) (a : PayloadPause f) (x : Task L s) (y : Task L a.saved)
    (work : ℕ) : Prop :=
  match x with
  | .empty zero => y=.empty zero ∧ work=1
  | .live v z =>
    ∃next,(∀h,dispatch ports load v z h f=(.pause next,work)) ∧ y=.live v next

theorem stop (keys : Ranked L) (ports : ProbeTree.Interval.Ports L) (idx : Indexed route L load s.rows) (h : History s) (a : PayloadPause f) (x : Task L s) :
    ∃y work,Stopped ports load a x y work ∧ Nonempty (History a.saved) ∧ work+energy y≤energy x+1 := by
  have hist : History a.saved := h.update a.observed
  cases x with
  | empty zero => exact ⟨.empty zero,1,⟨rfl,rfl⟩,⟨hist⟩,by simp [energy,Nat.add_comm]⟩
  | live v z =>
    obtain ⟨next,k,run,fee⟩ := on_pause z f.change (oracle v s.old) (oracle v f.colors) a.covered
    exact ⟨_,k,⟨next,fun old => (actual keys ports idx v z old f).trans run,rfl⟩,⟨hist⟩,fee⟩

def Cut (ports : ProbeTree.Interval.Ports L) (load : ι → Candidate S) (a : PayloadPivot f) (x : Task L s)
    (tag : Option PhaseRef) (l : Open L a.left) (r : Open L a.right) (work : ℕ) : Prop :=
  match x with
  | .empty _ => False
  | .live v z =>
    ∃pivot,(∀h,dispatch ports load v z h f=(.split pivot,work)) ∧
      load pivot=.real a.row tag ∧
      l.tips=some (z.ends.first,pivot) ∧ r.tips=some (pivot,z.ends.last)

end Exact
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
