module

public import DCH.Merger.ReestablishReverseSaved
import Mathlib.Tactic

/-! Transport a whole untouched reverse archive, including a suspended
three-block join. No splitter query is needed; the exact closed cursor
and both kinds of saved energy persist. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical

/-- One incident guard record carries the equality tag and the two
abscissas used by the outward guard walks. -/
structure Signal where
  crossing : Bool
  left : ℝ
  right : ℝ

def signal {S T : Finset Point} {H : Finset Shortcut} : SiteEnd S T H → Signal
  | .selected c => ⟨false,c.left.1,c.right.1⟩
  | .equality e => ⟨true,e.point.1,e.point.1⟩

/-- The last two components refer to the records at the two incident
stations. One copy of the guard fields suffices at a shared station. -/
abbrev SearchSlot := Point × Point × SearchToken × Signal × Signal

end DCH.Merger.Historical

namespace DCH.Merger.Historical.ReverseWing
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {v : SpliceView} {l r : Point} {d : Bool} (w : ReverseWing v V T l r d)
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "End" => SiteEnd T S K
local notation "off" => Before (l:=l) (r:=r) (d:=d)
def token {table : CandidateTable V} {p q : Old} : HeldCell table p q → SearchToken
  | .payload archive => numericToken archive.saved
  | .joined _ _ _ s .. => .gap s.keys s.splitter

/-- An untouched interval is identified by its endpoints and the complete
sequence of resident searches. The list is a description of linked cells. -/
def tokens {table : CandidateTable V} {p q : Old} : HeldSites table p q → List SearchSlot
  | .done _ => []
  | .step (p:=a) (q:=b) c t => (a.point,b.point,token c,signal a,signal b)::tokens t

theorem gap_token {xs ys : List ℝ} {a : Closed ℝ xs} {b : Closed ℝ ys}
    (eq : xs=ys) (kept : HEq a b) : SearchToken.gap xs a=.gap ys b := by
  subst ys
  cases kept
  rfl

include w

theorem signal_end (p : Old) (out : off p.point.1) : signal (w.endpoint p out)=signal p := by
  cases p with
  | equality => rfl
  | selected c =>
    change off c.origin.1 at out
    change Signal.mk false (w.selected c out).left.1 (w.selected c out).right.1=_
    rw [w.left_exit,w.right_exit]
    rfl

def reader (read : ℝ→SiteInput V) (fallback : SiteInput T) (x : ℝ) : SiteInput T :=
  if h : off (read x).p.1 then ⟨(read x).p,(VertexRays.exists_at (w.retained (read x).ray.vertex h)).some⟩ else fallback

theorem reader_point (read : ℝ→SiteInput V) (fallback : SiteInput T) {x : ℝ} (h : off (read x).p.1) :
    (w.reader read fallback x).p=(read x).p := by simp [reader,h]

theorem gap {p q : C} (hp : off p.origin.1) (hq : off q.origin.1) (read : ℝ→SiteInput V) (s : GapState read p q) (sep : p.right.1<q.left.1) :
    ∃ (input : ℝ→SiteInput T) (next : GapState input (w.selected p hp) (w.selected q hq)),
      next.keys=s.keys ∧ HEq next.splitter s.splitter := by
  let pp := w.selected p hp
  let qq := w.selected q hq
  let get := w.reader read ⟨pp.origin,pp.rays⟩
  have source (x : ℝ) (m : x∈s.keys) : off (read x).p.1 := by rw [s.rows.key x m]; exact w.within hp hq (s.rows.extent x m)
  have id_ (x : ℝ) (m : x∈s.keys) : (get x).p=(read x).p := w.reader_point read _ (source x m)
  have rows : SiteRows get pp.origin qq.origin s.keys := by
    refine ⟨s.rows.sorted,fun x m => (congrArg Prod.fst (id_ x m)).trans (s.rows.key x m),s.rows.extent,?_⟩
    intro z vert pos
    obtain ⟨n,eq,old,_⟩ := w.neighbors vert (w.within hp hq pos)
    exact s.rows.complete z (eq ▸ old.vertex) pos
  have colors : SiteBits get pp qq s.keys s.splitter.colors := by
    intro i hi
    have m := List.getElem_mem hi
    have direct := w.directions (read s.keys[i]).ray (get s.keys[i]).ray (id_ _ m).symm (source _ m)
    change _ = (decide (rightShadowTest _ (w.selected p hp).right),decide (leftShadowTest _ (w.selected q hq).left))
    rw [w.right_exit p hp,w.left_exit q hq]
    rw [s.colors i hi]
    apply Prod.ext <;> apply decide_eq_decide.mpr <;> simp only [rightShadowTest,leftShadowTest,←direct.1,←direct.2,id_ _ m]
  have sep' := ((congrArg Prod.fst (w.right_exit p hp)).trans_lt sep).trans_eq (congrArg Prod.fst (w.left_exit q hq)).symm
  have all (u : Point) (ray : VertexRays T u) (h : u.1∈Icc pp.origin.1 qq.origin.1) : rightShadowTest ray pp.right ∨ leftShadowTest ray qq.left := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (rows.complete u ray.vertex h)
    have point : (get s.keys[i]).p=u := eq ▸ rows.lookup ray.vertex h
    have dirs := (get s.keys[i]).ray.directions_congr ray point
    have no := mt (colors.uncolored i hi).mpr (s.covered (i+1))
    simp only [rightShadowTest,leftShadowTest,dirs.1,dirs.2,point] at no ⊢
    exact Classical.byContradiction (fun neg => no (not_or.mp neg))
  let next : GapState get pp qq := ⟨s.keys,s.splitter,rows,colors,s.covered,
    coveredSite_gap pp qq (pp.origin_mem.2.trans_lt (sep'.trans_le qq.origin_mem.1)) sep' all⟩
  exact ⟨get,next,rfl,HEq.rfl⟩

omit w in
private theorem sameCredit {xs ys : List ℝ} {a : Closed ℝ xs} {b : Closed ℝ ys} (eq : xs=ys) (kept : HEq a b) :
    joinedAnswerCredit (.pause a)=joinedAnswerCredit (.pause b) := by subst ys; cases kept; rfl

theorem held {table : CandidateTable V} {p q : Old} (hp : off p.point.1) (hq : off q.point.1) (cell : HeldCell table p q) (tab : CandidateTable T) :
    ∃ next : HeldCell tab (w.endpoint p hp) (w.endpoint q hq), token next=token cell ∧ next.energy=cell.energy := by
  cases cell with
  | payload archive =>
    obtain ⟨a,_,_,same,bank⟩ := w.saved hp hq archive tab
    exact ⟨.payload a,same,bank⟩
  | joined p q read s sep full rows frame keys =>
    obtain ⟨input,next,eq,same⟩ := w.gap hp hq read s sep
    have order := p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1)
    obtain ⟨nr,nf,ns,size⟩ := w.rebase_spec full rows frame hp hq order.le tab
    have nkeys := congrArg (List.map Prod.fst) ns
    simp only [List.map_map,Function.comp_def] at nkeys
    have sep' := ((congrArg Prod.fst (w.right_exit p hp)).trans_lt sep).trans_eq (congrArg Prod.fst (w.left_exit q hq)).symm
    let out := HeldCell.joined (table:=tab) _ _ input next sep' _ nr nf (eq.trans (keys.trans nkeys.symm))
    exact ⟨out,gap_token eq same,by change joinedAnswerCredit (.pause next.splitter)+4*(rebase (v:=v) (d:=d) tab full).size+4=joinedAnswerCredit (.pause s.splitter)+4*full.size+4; rw [sameCredit eq same,size]⟩

theorem sites {table : CandidateTable V} {p q : Old} (hp : off p.point.1) (hq : off q.point.1) (s : HeldSites table p q) (tab : CandidateTable T) :
    ∃ next : HeldSites tab (w.endpoint p hp) (w.endpoint q hq), next.energy=s.energy := by
  induction s with
  | done p => exact ⟨.done _,rfl⟩
  | @step p q r c tail ih =>
    have mid := w.within hp hq ⟨c.order.1.le,tail.order⟩
    obtain ⟨head,_,cost⟩ := w.held hp mid c tab
    obtain ⟨rest,budget⟩ := ih mid hq
    exact ⟨.step head rest,congrArg₂ Nat.add cost budget⟩

end DCH.Merger.Historical.ReverseWing
