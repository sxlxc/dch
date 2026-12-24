module

public import DCH.Merger.Machine.ScanPivotGuarded
public import DCH.Splitter.ProbeShared
import Mathlib.Tactic

/-! Use one shared level-linked index for the whole backing sequence. An interval is represented by its two end fingers and suspended position. Its old coloring is a specification of the callback history. -/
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

variable {ι : Type} {t : FingerTree.Links ι ℕ} {L : FingerTree.Layout t}
  {sl : Slice (SiteInput S)} {p q : SiteEnd S T G} {s : PayloadState S}

/-- Absolute start and stop agree with the window of the original
candidate sequence. No child copying or rank relabeling takes place. -/
structure Window (L : FingerTree.Layout t) (sl : Slice (SiteInput S)) where
  positive : sl.first<sl.past
  bounded : sl.past≤L.n

def Window.span (v : Window L sl) : Span L := ⟨sl.first,sl.past,v.positive,v.bounded⟩

def Indexed (r : Router) (L : FingerTree.Layout t) (load : ι → Candidate S)
    (sl : Slice (SiteInput S)) :=
  ∀leaf,L.height leaf=0 → ∀i (hi : i<sl.size),L.start leaf=sl.first+i →
    load leaf=.real (sl.get i hi) (r.choose (sl.first+i))

variable {load : ι → Candidate S}

theorem Indexed.sub (index : Indexed route L load sl)
    {a b} (h : a ≤ b) (hb : b ≤ sl.size) :
    Indexed route L load (sl.sub a b h hb) := by
  intro leaf level i hi rank
  rw [Slice.sub_size] at hi
  change L.start leaf=sl.first+a+i at rank
  rw [Nat.add_assoc] at rank
  exact (index leaf level (a+i) (by omega) rank).trans
    (by simp [Slice.get,Slice.sub,Nat.add_assoc])

/-- The padded coloring on each real leaf of the window is exactly its
two geometric tests. -/
theorem inspected (v : Window L s.rows) (idx : Indexed route L load s.rows)
    (f : PayloadQuery s p q) (leaf : ι) (level : L.height leaf=0)
    (inside : s.rows.first≤L.start leaf ∧ L.start leaf<s.rows.past) :
    ProbeTree.Item.inspect (fun a => a.test p.redExit q.blueExit) (load leaf) =
      (v.span.pad f.colors).inspect (L.start leaf+1) := by
  let j := L.start leaf-s.rows.first
  have eq : L.start leaf=s.rows.first+j := by unfold j;omega
  have bound : j<s.rows.size := by unfold j Slice.size;omega
  rw [idx leaf level j bound eq,ProbeTree.Item.inspect]
  refine (f.bits j bound).trans ?_
  change (_,_)=(_,_)
  apply Prod.ext
  · change decide (j+1≤f.colors.redEnd.val)=decide (L.start leaf+1≤s.rows.first+f.colors.redEnd.val)
    simp only [decide_eq_decide];omega
  · change decide (f.colors.beforeBlue.val<j+1)=decide (s.rows.first+f.colors.beforeBlue.val<L.start leaf+1)
    simp only [decide_eq_decide];omega

/-- The two fresh children of any successful level-linked search are
usable immediately. Their endpoints and pivot agree with the two
inclusive geometric slices. -/
theorem children (v : Window L s.rows) (idx : Indexed route L load s.rows)
    (f : PayloadQuery s p q) {i : ℕ} (hit : (v.span.pad f.colors).Uncolored i)
    (b : OracleArray.ProbeTree.Interval.Children hit) :
    ∃j,∃hj : j<s.rows.size, f.colors.Uncolored (j+1) ∧
      load b.pivot=.real (s.rows.get j hj) (labels route s (j+1)) ∧
      Indexed route L load (s.rows.left (j+1) hj) ∧
      Indexed route L load (s.rows.right (j+1) hj) ∧
      (Span.left hit).base=(s.rows.left (j+1) hj).first ∧
      (Span.left hit).past=(s.rows.left (j+1) hj).past ∧
      (Span.right hit).base=(s.rows.right (j+1) hj).first ∧
      (Span.right hit).past=(s.rows.right (j+1) hj).past ∧
      b.left.ends.last=b.pivot ∧ b.right.ends.first=b.pivot := by
  obtain ⟨lo,hi,free⟩ := Span.within hit
  change s.rows.first< i at lo
  change i≤s.rows.past at hi
  let j := i-s.rows.first-1
  have hj : j<s.rows.size := by unfold Slice.size j;omega
  have off : j+1=i-v.span.base := by change j+1=i-s.rows.first;unfold j;omega
  refine ⟨j,hj,off.symm ▸ free,?_,idx.sub (Nat.zero_le _) hj,idx.sub (by omega) le_rfl,
    ?_,?_,?_,?_,b.shared⟩
  · have rank : L.start b.pivot=s.rows.first+j := by rw [b.ordinal];unfold j;omega
    simpa only [labels,Nat.add_sub_cancel] using idx _ b.level j hj rank
  all_goals simp only [Span.left,Span.right,Window.span,Slice.left,Slice.right,Slice.sub]
  all_goals have := s.rows.order;try dsimp only [j,Slice.size]
  all_goals omega

end Shared

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
