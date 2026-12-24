module

public import DCH.Merger.Machine.ScanPivotPaidTree
public import DCH.Merger.Machine.ScanPivotBudget
import Mathlib.Tactic

/-! Relate a retained linked cursor to its exact search slot. The candidate frame, endpoints and saved token together determine the slice and scalar bracket. No scan or reinitialization is required when a slot is reused. -/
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


namespace Incremental
open OracleArray.ProbeTree.Replay
open Exact

variable {a b : Point} {other : PayloadState S} {bs cs : List SearchSlot} {i j : ℕ}

theorem first_le {l r : Slice (SiteInput S)}
    (left : CandidateFrame table a b l) (right : CandidateFrame table a b r)
    (rows : SliceRows a b r) (ord : a.1≤b.1) : l.first ≤ r.first := by
  by_contra! gt
  have lim : l.past≤(UpperChain S).length := l.bound.trans_eq
    ((congrArg Array.size left.backing).trans table.size)
  have idx := gt.trans_le (l.order.trans lim)
  have below := left.earlier _ idx gt
  by_cases pos : 0 < r.size
  · have mem : r.get 0 pos ∈ r.items := by rw [←r.atIndex 0 pos];apply List.getElem_mem
    have above := (rows.contained _ mem).1
    obtain ⟨valid,point⟩ := CandidateFrame.at_point right.backing 0 pos
    rw [point] at above
    exact below.not_ge above
  · have high := right.later _ idx (by unfold Slice.size at pos;omega)
    exact below.not_ge (ord.trans high.le)

theorem same_state
    (f : CandidateFrame table a b s.rows) (g : CandidateFrame table a b other.rows)
    (rows : SliceRows a b s.rows) (cols : SliceRows a b other.rows)
    (ord : a.1≤b.1) (eq : numericToken s=numericToken other) : s=other := by
  have first := le_antisymm (first_le f g cols ord) (first_le g f rows ord)
  have size := (SearchToken.numeric.inj eq).1
  have data := f.backing.trans g.backing.symm
  have past : s.rows.past = other.rows.past := by
    have := s.rows.order
    have := other.rows.order
    unfold Slice.size at size
    omega
  have slices : s.rows=other.rows := by
    revert first data past
    generalize s.rows=l, other.rows=r
    cases l;cases r
    simp only [Slice.mk.injEq]
    exact fun i v j => ⟨v,i,j⟩
  cases s;cases other
  dsimp only at slices
  cases slices
  cases eq
  rfl

/-- Each linked handle stores the endpoint fingers and its suspended cursor.
The scalar state, candidate frame and comparisons justify the handle. -/
inductive Receipt (table : CandidateTable S) (L : FingerTree.Layout t) : SearchSlot → ℕ → Prop
  | saved {p q s left right} (task : Task L s) (hist : History s)
      (frame : CandidateFrame table p q s.rows) (rows : SliceRows p q s.rows) :
      Receipt table L (p,q,numericToken s,left,right) (deposit task)
  | opened {p q : Point} {s : PayloadState S} {left right : Signal}
      (tips : Open L s.rows) (crossing : left.crossing=true ∨ right.crossing=true)
      (frame : CandidateFrame table p q s.rows) (rows : SliceRows p q s.rows) :
      Receipt table L (p,q,numericToken s,left,right) 0

inductive Book (table : CandidateTable S) (L : FingerTree.Layout t) : List SearchSlot → ℕ → Prop
  | nil : Book table L [] 0
  | cons {slot slots n k} (head : Receipt table L slot n) (tail : Book table L slots k) :
      Book table L (slot::slots) (n+k)

theorem Book.append (x : Book table L bs i) (y : Book table L cs j) :
    Book table L (bs++cs) (i+j) := by
  induction x with
  | nil => simpa using y
  | cons z _ ih =>
    rw [Nat.add_assoc]
    exact .cons z ih

theorem Book.split (x : Book table L (bs++cs) i) :
    ∃m n,Book table L bs m ∧ Book table L cs n ∧ i=m+n := by
  induction bs generalizing i with
  | nil => exact ⟨0,i,.nil,x,(Nat.zero_add _).symm⟩
  | cons v _ ih =>
    cases x with
    | cons h k =>
      obtain ⟨m,n,u,w,rfl⟩ := ih k
      exact ⟨_,n,.cons h u,w,(Nat.add_assoc ..).symm⟩

theorem Receipt.take {left right : Signal}
    (h : Receipt table L (a,b,numericToken s,left,right) i)
    (frame : CandidateFrame table a b s.rows) (rows : SliceRows a b s.rows) (ord : a.1≤b.1) :
    (∃task : Task L s,Nonempty (History s) ∧ i=deposit task) ∨
      (Nonempty (Open L s.rows) ∧ (left.crossing=true ∨ right.crossing=true) ∧ i=0) := by
  generalize tok : numericToken s=token at h
  cases h with
  | saved task hist f rs =>
    cases same_state frame f rows rs ord tok
    exact .inl ⟨task,⟨hist⟩,rfl⟩
  | opened tips crossing f rs =>
    cases same_state frame f rows rs ord tok
    exact .inr ⟨⟨tips⟩,crossing,rfl⟩

def Resident (table : CandidateTable S) (r : Router) (L : FingerTree.Layout t)
    (load : ι → Candidate S) := ∀sl : Slice (SiteInput S),sl.data=table.data → Indexed r L load sl

theorem resident (table : CandidateTable S) (r : Router) :
    Resident table r (baseLayout table.data.size) (payload r table.data) := by
  intro sl eq
  rw [←eq]
  exact indexed r sl

end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
