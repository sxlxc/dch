module

public import DCH.Merger.Machine.ScanPivotFamilies
import Mathlib.Tactic

/-! Bulk load by looking ahead at most four links. A whole row uses pairs and a final triple when necessary. Each round pays for allocating the parent, wiring both directions and copying its two bounding keys and two leaf links. -/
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
open FingerTree FingerTree.Bulk
namespace Build
variable {n d i : ℕ}
local notation "A" => Address (n+1)

/-- One level with consecutive parents allocated in output order. -/
inductive Pack : A → A → ℕ → Prop
  | last₂ {a b u}
      (ab : right a=some b) (end_ : right b=none)
      (writes : Family u (.two a b)) (stop : right u=none) : Pack a u 24
  | last₃ {a b c u}
      (ab : right a=some b) (bc : right b=some c) (end_ : right c=none)
      (writes : Family u (.three a b c)) (stop : right u=none) : Pack a u 24
  | more {a b c u v k}
      (ab : right a=some b) (bc : right b=some c) (look : right c≠none)
      (writes : Family u (.two a b))
      (next : right u=some v) (prev : left v=some u)
      (rest : Pack c v k) : Pack a u (24+k)

theorem pack {i : ℕ} (hd : d+1≤(n+1).log2) (hi : i<count (n+1) (d+1))
    {ok : 2*i<count (n+1) d} :
    Pack (node d (by omega) (2*i) ok) (node (d+1) hd i hi) (24*(count (n+1) (d+1)-i)) := by
  have size := count_succ (n+1) d
  have last : 2*i+1<count (n+1) d := by omega
  have below : d≤(n+1).log2 := by omega
  have ab := (linked (hd:=below) (hi:=ok) last).1
  rcases lt_or_eq_of_le (show i+1≤count (n+1) (d+1) from hi) with more|done
  · have third : 2*i+2<count (n+1) d := by omega
    have fourth : 2*i+2+1<count (n+1) d := by omega
    have bc := (linked (hd:=below) (hi:=last) third).1
    have cd := (linked (hd:=below) (hi:=third) fourth).1
    have uv := linked (hd:=hd) (hi:=hi) more
    have tail := pack hd more (ok:=by omega)
    rw [show 24*(count (n+1) (d+1)-i)=24+24*(count (n+1) (d+1)-(i+1)) by omega]
    refine .more ab bc (by rw [cd];simp) (pair (by omega)) uv.1 uv.2 ?_
    simpa only [Nat.mul_add,Nat.mul_one] using tail
  · rw [show 24*(count (n+1) (d+1)-i)=24 by omega]
    by_cases third : 2*i+2<count (n+1) d
    · have bc := (linked (hd:=below) (hi:=last) third).1
      exact .last₃ ab bc (end_row (by omega)) (triple done) (end_row done)
    · exact .last₂ ab (end_row (by omega)) (pair (by omega)) (end_row done)
termination_by count (n+1) (d+1)-i
decreasing_by omega

inductive Raise : A → ℕ → Prop
  | root {u} (alone : right u=none) (stop : parent u=u) : Raise u 2
  | step {u v m k} (row : Pack u v m) (head_ : left v=none) (rest : Raise v k) :
      Raise u (m+2+k)

theorem raise {d : ℕ} (hd : d≤(n+1).log2) :
    ∃k, Raise (node d hd 0 (count_pos (Nat.succ_pos _) hd)) k ∧ k≤26*count (n+1) d := by
  rcases hd.lt_or_eq with lt|eq
  · have pos : 0<count (n+1) (d+1) := count_pos (Nat.succ_pos _) lt
    have row := pack (n:=n) (d:=d) lt pos (ok:=by have := count_succ (n+1) d;omega)
    obtain ⟨k,rest,fee⟩ := raise (d:=d+1) lt
    have := count_succ (n+1) d
    exact ⟨_,.step row (first_row _) rest,by omega⟩
  · subst d
    have h : count (n+1) (n+1).log2=1 := root_count (Nat.succ_pos n)
    exact ⟨2,.root (end_row h.symm) (by simp [parent,node]),by omega⟩
termination_by (n+1).log2-d
decreasing_by omega

end Build
end Incremental
end Shared
end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
