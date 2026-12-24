module
public import DCH.Unified.Merger.SpineCore.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}

open PhysMergerStep
open Physical.PaperReplace.Stations (interval_member)

theorem reverse_check {i : EdgeEquality V S L}
    (match_ : (Pin.edge d z).matches τ d (.equality i)) (col : Pin.column c d z = i.point.1)
    (off : key d query.1 < key d (Pin.column c d z))
    (one : S = Stu A (!b)) (two : V = Stu A b) :
    Check τ A b d query c bound z := by
  subst S V
  refine ⟨false,true,⟨b,L,.equality i,match_,by simp,?_⟩,?_,by simp⟩
  · rw [col] at off
    cases d <;> simp [key] at off <;> simp [direction,DisjointCoreFront.Across,Compare.place,useRay,SiteEnd.point,off]
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨eq,le⟩
  exact off.not_ge (eq.symm ▸ le)

def Tests (w : History.Guarded τ S V T H L ss us v l r own)
    (A : Inputs) (b : Bool) (c : Columns) (z : SiteData) :=
  Check τ A b false l c w.faces.p.point.1 z ∧ Check τ A b true r c w.faces.q.point.1 z

theorem marks (sharp : Sharp w) (one : S = Stu A (!b)) (two : V = Stu A b)
    (fw : Reflects τ S V H ss c) (bw : Reflects τ V S L us c)
    (s : Sites table p q) {rows : List (Bool × SiteData)}
    (start : w.faces.p.point.1 ≤ p.point.1) (last : q.point.1 ≤ w.faces.q.point.1)
    (sub : p::s.records ⊆ w.faces.p::w.faces.part.live.records)
    (left : stream false rows ⊆ ss) (right : stream true rows ⊆ us)
    (al : List.Forall₂ (HistoricalRow τ v L) s.bands rows) :
    ∀ z ∈ rows.map Prod.snd, Tests w A b c z := by
  induction s generalizing rows with
  | done => cases al;simp
  | @step p u q cell tail ih =>
    cases al with
    | @cons _ pair _ more hd rest =>
      rcases pair with ⟨flag,z⟩
      have mp := interval_member w.faces.part (sub List.mem_cons_self)
      have mu := interval_member w.faces.part (sub (List.mem_cons_of_mem _ List.mem_cons_self))
      have end_ := tail.order.trans last
      have next := ih (start.trans cell.width.le) last (fun _ m => sub (.tail _ m))
        (rows:=more) (by cases flag;exact fun _ m => left (.tail _ m);exact left)
        (by cases flag;exact right;exact fun _ m => right (.tail _ m)) rest
      intro y my
      rcases List.mem_cons.mp my with rfl|m
      · cases cell with
        | forward a e =>
          cases flag
          · obtain ⟨low,high,_⟩ := hd
            obtain ⟨lo,hi⟩ := fw _ (left List.mem_cons_self) _ _ low high
            exact ⟨forward_check _ w.faces.first sharp.1 mp start low lo one two,
              forward_check _ w.faces.last sharp.2 mu (neg_le_neg end_) high hi one two⟩
          contradiction
        | reverse i j lt neg =>
          cases flag
          · contradiction
          obtain ⟨a,e,le,ri,_,low,high,_⟩ := hd
          obtain ⟨lo,hi⟩ := bw _ (right List.mem_cons_self) (.equality a) (.equality e) low high
          obtain ⟨lhs,rhs⟩ := reverse_limits sharp i j start end_ lt mp mu neg
          exact ⟨reverse_check (i:=a) low lo (lhs.trans_eq (lo.trans (congrArg Prod.fst le)).symm)
            one two,reverse_check (i:=e) high hi (neg_lt_neg
              ((hi.trans (congrArg Prod.fst ri)).trans_lt rhs)) one two⟩
      exact next _ m

end Seek

end DCH.Unified.Merger.SpineCore
