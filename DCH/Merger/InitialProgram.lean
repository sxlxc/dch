module

public import DCH.Merger.InitialBraces
public import DCH.Merger.InitialRowCost
import Mathlib.Tactic

/-! Creation of the logical archive, including its two ordered
payload tapes, the two clipped chains and the interleaved run headers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical OracleArray TreeSplitter
open scoped Classical

namespace Seeding

open Set MarkerGap
variable {A B : List Point}

open Exchange GuardIndex
open Cslib.Algorithms.Lean
variable {ha : A=UpperChain A.toFinset} {hb : B=UpperChain B.toFinset}
    {left : Directional A B ha} {right : Directional B A hb}

abbrev Pieces (left : Directional A B ha) :=
  HeldSegment B.toFinset left.out.cuts.toFinset (storedRows A ha)

structure Creation (A B : List Point) (ha : A=UpperChain A.toFinset) (hb : B=UpperChain B.toFinset) where
  left : Directional A B ha
  right : Directional B A hb
  runs : List (Pieces left ⊕ Pieces right)
  visits : ℕ

namespace Creation

variable (c : Creation A B ha hb)

def work := (tape A ha).time+(tape B hb).time+c.left.work+c.right.work+c.visits

structure Runs : Prop where
  first : c.left.Runs
  second : c.right.Runs
  merge : Weave c.left.pieces c.right.pieces c.runs c.visits

abbrev End := EdgeEquality A.toFinset B.toFinset c.left.out.cuts.toFinset

abbrev Image (e f : c.End) := Prepared e f c.left.pieces c.right.pieces c.left.energy c.right.energy

structure Correct : Prop where
  first : c.left.Correct
  second : c.right.Correct
  valid : ∃ e f : c.End, Nonempty (c.Image e f)

variable {c}

theorem Directional.size (run : left.Runs) (ok : left.Correct) :
    left.pieces.length≤A.length+B.length+2 := by
  have seams : (realBands A B).length≤(gates A B).length :=
    (List.length_map ..).le.trans ((List.length_filter_le ..).trans (neighbors_length _))
  rw [←List.length_map (f:=columns) (as:=left.pieces),run.columns,ok.actual]
  have hit := meetings_linear A B
  have bound := gates_length A B
  omega

theorem time (run : c.Runs) (ok : c.Correct) :
    c.work+c.left.energy+c.right.energy+seedBank c.left.last+seedBank c.right.last ≤
      476*(1+A.length+B.length) := by
  have one := Directional.size run.first ok.first
  have two := Directional.size run.second ok.second
  have cost := run.merge.account.1
  have l := ok.first.cost
  have r := ok.second.cost
  rw [work,(tape_spec A ha).1,(tape_spec B hb).1]
  omega

def reserve {e f : c.End} (v : c.Image e f) (csp : ℕ) := archivePotential A.toFinset B.toFinset
  v.front.selected (v.back.selections.image PointCertificate.origin) v.front.energy v.back.energy csp

theorem account (run : c.Runs) (ok : c.Correct) {e f : c.End} (v : c.Image e f) (csp : ℕ) :
    c.work+reserve v csp≤(544+7*(csp+3))*(1+A.length+B.length) ∧
    ArchiveSpace.volume v.front v.back≤12*(A.length+B.length) := by
  have time_ := time run ok
  have card := Nat.add_le_add (List.toFinset_card_le A) (List.toFinset_card_le B)
  have bound := Nat.mul_le_mul_left (68+7*(csp+3)) (card.trans
    (show A.length+B.length≤1+A.length+B.length by omega))
  obtain ⟨size,charge⟩ := v.initial.space csp
  refine ⟨?_,size.trans (Nat.mul_le_mul_left _ card)⟩
  unfold reserve
  have total := Nat.add_le_add (show c.work≤476*(1+A.length+B.length) by omega) (charge.trans bound)
  rw [←Nat.add_mul] at total
  exact total.trans_eq (by ring)

theorem build (legal : (Inputs.mk A B).Legal) (gp : GeneralPosition (A.toFinset∪B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) (crossed : Crossed A.toFinset B.toFinset) :
    ∃ c : Creation A B legal.1 legal.2, c.Runs ∧ c.Correct := by
  have swapped : (Inputs.mk B A).Legal := ⟨legal.2,legal.1⟩
  have gp' : GeneralPosition (B.toFinset∪A.toFinset : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨p,exec,ok⟩ := Seeding.Directional.build legal gp dis
  obtain ⟨q,rev,side⟩ := Seeding.Directional.build swapped gp' dis.symm
  have geom : Exchange.Geometry A.toFinset B.toFinset p.out.cuts.toFinset q.out.cuts.toFinset :=
    ⟨gp,dis,ok.cuts,side.cuts⟩
  obtain ⟨e,f,x,y,w,range,otherRange⟩ := crossed.frame geom
  have a := exec.columns.trans ok.actual
  have b := rev.columns.trans side.actual
  have eq : realBands A B=realBands (UpperChain A.toFinset) (UpperChain B.toFinset) :=
    congrArg₂ realBands legal.1 legal.2
  have eq' : realBands B A=realBands (UpperChain B.toFinset) (UpperChain A.toFinset) :=
    congrArg₂ realBands legal.2 legal.1
  obtain ⟨runs,n,merge,valid⟩ := prepare exec.traces rev.traces (a.trans eq) (b.trans eq')
    (exec.four legal.2 gp dis) (rev.four legal.1 gp' dis.symm) w range otherRange
  exact ⟨⟨p,q,runs,n⟩,⟨exec,rev,merge⟩,ok,side,e,f,valid⟩

end Creation

end Seeding

end DCH.Merger
