module

public import DCH.Merger.ReestablishReverseRows
import Mathlib.Tactic

/-! Rebase an ordinary cached reverse splitter on an unchanged wing.
The old comparisons and the actual suspended search state carry across
the splice, including the number of steps already spent. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {v : SpliceView} {l r : Point} {d : Bool}
local notation "Old" => SiteEnd V S K
local notation "End" => SiteEnd T S K

def searchCast {n m : ℕ} (eq : m=n) (c : ProtectedColoring n) (s : State c) : (f : ProtectedColoring m) × State f := eq ▸ ⟨c,s⟩

theorem searchCast_spec {n m : ℕ} (eq : m=n) (c : ProtectedColoring n) (s : State c) :
    (∀ i, (searchCast eq c s).1.inspect i=c.inspect i) ∧ (∀ i, (searchCast eq c s).1.Uncolored i ↔ c.Uncolored i) ∧ (searchCast eq c s).2.moves=s.moves := by
  subst m
  exact ⟨fun _ => rfl,fun _ => Iff.rfl,rfl⟩

/-- The actual suspended search. The logical offset of a slice into a
chain can change after a splice without changing any of these fields. -/
inductive SearchToken where
  | numeric (n : ℕ) (c : ProtectedColoring n) (s : State c)
  | gap (keys : List ℝ) (s : Closed ℝ keys)

def numericToken (s : PayloadState V) := SearchToken.numeric s.rows.size s.old s.state

theorem searchCast_token {n m : ℕ} (eq : m=n) (c : ProtectedColoring n) (s : State c) :
    SearchToken.numeric m (searchCast eq c s).1 (searchCast eq c s).2=.numeric n c s := by
  subst m
  rfl

namespace ReverseWing
variable (w : ReverseWing v V T l r d)
include w

theorem red_exit (p : Old) (h : Before (l:=l) (r:=r) (d:=d) p.point.1) : (w.endpoint p h).redExit=p.redExit := by
  cases p with | equality => rfl | selected c => exact congrArg some (w.right_exit c h)
theorem blue_exit (p : Old) (h : Before (l:=l) (r:=r) (d:=d) p.point.1) : (w.endpoint p h).blueExit=p.blueExit := by
  cases p with | equality => rfl | selected c => exact congrArg some (w.left_exit c h)
theorem ordered {p q : Old} (hp : Before (l:=l) (r:=r) (d:=d) p.point.1) (hq : Before (l:=l) (r:=r) (d:=d) q.point.1) (ord : p.Ordered q) :
    (w.endpoint p hp).Ordered (w.endpoint q hq) := by
  cases p <;> cases q <;> first | exact ord | exact ⟨ord.1,((congrArg Prod.fst (w.right_exit _ hp)).trans_lt ord.2).trans_eq (congrArg Prod.fst (w.left_exit _ hq)).symm⟩

theorem within {a b z : ℝ} (ha : Before (l:=l) (r:=r) (d:=d) a) (hb : Before (l:=l) (r:=r) (d:=d) b) (range : z∈Icc a b) : Before (l:=l) (r:=r) (d:=d) z := by
  cases d
  · exact range.2.trans_lt hb
  · exact ha.trans_le range.1

theorem saved {table : CandidateTable V} {p q : Old} (hp : Before (l:=l) (r:=r) (d:=d) p.point.1) (hq : Before (l:=l) (r:=r) (d:=d) q.point.1)
    (former : Archived table p q) (tab : CandidateTable T) :
    ∃ next : Archived tab (w.endpoint p hp) (w.endpoint q hq),
      next.saved.rows=rebase (d:=d) (v:=v) tab former.saved.rows ∧ next.saved.state.moves=former.saved.state.moves ∧ numericToken next.saved=numericToken former.saved ∧
      next.cell.energy=former.cell.energy := by
  let s := former.saved.rows
  let t := rebase (d:=d) (v:=v) tab s
  obtain ⟨rows,frame,keys,size⟩ := w.rebase_spec s former.valid.1 former.frame hp hq former.valid.2.1.1.le tab
  let c := searchCast size former.saved.old former.saved.state
  obtain ⟨tests,clear,moves⟩ := searchCast_spec size former.saved.old former.saved.state
  let kept : PayloadState T := ⟨t,c.1,c.2⟩
  have valid : (StoredBand.normal (w.endpoint p hp) (w.endpoint q hq) kept).Valid := by
    refine ⟨by simpa only [point] using rows,w.ordered hp hq former.valid.2.1,?_,fun i h => former.valid.2.2.2 i ((clear i).mp h)⟩
    intro i hi
    have oi : i<s.size := size ▸ hi
    have eq := congrArg (fun xs => xs[i]?) keys
    have same : (t.get i hi).p=(s.get i oi).p := by
      change (t.items.map SiteInput.p)[i]?=(s.items.map SiteInput.p)[i]? at eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem (show i<t.items.length by simpa using hi),List.getElem?_eq_getElem (show i<s.items.length by simpa using oi),Option.map_some,Option.some.injEq] at eq
      simpa only [t.atIndex i hi,s.atIndex i oi] using eq
    have mem : s.get i oi∈s.items := by rw [←s.atIndex]; apply List.getElem_mem
    have out := w.within hp hq (former.valid.1.contained _ mem)
    change (t.get i hi).test (w.endpoint p hp).redExit (w.endpoint q hq).blueExit=c.1.inspect (i+1)
    rw [red_exit,blue_exit,tests]
    exact (w.colors _ _ same.symm out _ _).symm.trans (former.valid.2.2.1 i oi)
  let next : Archived tab (w.endpoint p hp) (w.endpoint q hq) := ⟨kept,valid,by simpa only [point] using frame⟩
  have ncredit : sliceCredit t=sliceCredit s := by simp only [sliceCredit,Slice.credit,size,t,s]
  have bank : kept.credit=former.saved.credit := by change sliceCredit t-searchSpent c.2.moves=sliceCredit s-searchSpent former.saved.state.moves; rw [ncredit,moves]
  refine ⟨next,rfl,moves,searchCast_token size _ _,?_⟩
  rw [Archived.cell_energy,Archived.cell_energy]
  cases p <;> cases q <;> first | exact ncredit | exact bank

end ReverseWing
end DCH.Merger.Historical
