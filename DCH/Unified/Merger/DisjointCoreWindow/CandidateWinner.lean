module
public import DCH.Unified.Merger.DisjointCoreWindow.CandidateCover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Filter

def winnerWord (x : Data) (lo p hi : Loc) :=
  ownerWord (choiceOf x lo) (choiceOf x p) (choiceOf x hi)

variable {x : Data} {b flip : Bool} {root : ℕ} {h : Heap} {lo hi : Loc} {c : Cut}
  {a : Anchors} {τ : Params} {A I : Inputs} {view : SpliceView} {U K : Finset Point}
  {q : TaggedPoint} {xs : List Point} {u : Name}

def Above (τ : Params) (c : Cut) (q : TaggedPoint) :=
  ∃ k, c.symbolic.evalOption τ = some k ∧ k.height (q.eval τ).1 < (q.eval τ).2

theorem TestCase.unique_above (tst : TestCase x b a lo hi τ A U view)
    (graph : Graph x root h) (shrink : upperClosure U ⊆ upperClosure (A.side b).toFinset)
    (mq : q.eval τ ∈ view.patch) {d : Cut} (mc : c ∈ x.cuts b) (md : d ∈ x.cuts b)
    (high : Above τ c q) (above : Above τ d q) : c = d := by
  obtain ⟨k,ek,hk⟩ := high
  obtain ⟨j,ej,hj⟩ := above
  have mk : k ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,ek⟩)
  have mj : j ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d,md,ej⟩)
  have vert : q.eval τ ∈ upperVertices U := mem_upperChain.mp (by rw [tst.valid.new_patch];simp [mq])
  obtain ⟨z,le,top⟩ := shrink vert.1
  by_cases eq : k = j
  · subst j;exact cut_eval_inj graph tst.direction mc md ek ej
  exact (Set.disjoint_left.mp (tst.direction.apart mk mj eq)
    (show (q.eval τ).1 ∈ k.extent _ from ⟨z,hk.le.trans le,top⟩) ⟨z,hj.le.trans le,top⟩).elim

theorem TestCase.winner (tst : TestCase x b a lo hi τ A U view)
    (graph : Graph x root h) (shrink : upperClosure U ⊆ upperClosure (A.side b).toFinset)
    (mq : q.eval τ ∈ view.patch)
    (sign : ∀ d ∈ x.cuts b, strictlyAbove q (lineOf d) = true ↔ Above τ d q)
    (mc : c ∈ x.cuts b) :
    winnerWord x lo a.pivot hi q = .ptr c.addr ↔ Above τ c q := by
  let test := fun z : ℕ × SymShortcut => strictlyAbove q z.2
  let cs := candidates x lo a.pivot hi
  change (cs.find? test).elim Word.nil (fun z => .ptr z.1) = _ ↔ _
  cases e : cs.find? test with
  | none =>
    refine ⟨by simp,?_⟩
    intro high
    obtain ⟨k,ev,lt⟩ := high
    have m := tst.sufficient graph shrink mq mc ev lt
    exact ((List.find?_eq_none.mp e _ m) ((sign _ mc).mpr ⟨k,ev,lt⟩)).elim
  | some pair =>
    obtain ⟨i,s⟩ := pair
    obtain ⟨d,md,r⟩ := candidate_origin graph tst.lane (List.mem_of_find?_eq_some e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    have high := (sign d md).mp (show test (d.addr,lineOf d) from List.find?_some e)
    change Word.ptr d.addr = _ ↔ _
    constructor
    · intro eq;rw [← cut_addr_inj graph md mc (Word.ptr.inj eq)];exact high
    intro yes
    rw [tst.unique_above graph shrink mq md mc high yes]

theorem packet_signs (_graph : Graph x root h) (logic : Logical x I K u)
    (b flip : Bool) (xs : List Point) :
    ∀ᶠ τ in levels, ∀ q ∈ packet flip b xs, ∀ c ∈ x.cuts b,
      strictlyAbove q (lineOf c) = true ↔ Above τ c q := by
  filter_upwards [suite_agrees (I.points ∪ xs.toFinset ∪ cutPts x b),logic.cert] with τ suite cert
  intro q mq c mc
  obtain ⟨k,ev,_⟩ := cut_eval (cert.directions b) mc
  have match_ : (lineOf c).MatchesAt τ k := by
    unfold SymbolicCreate.SymShortcut.evalOption at ev
    split at ev
    · cases Option.some.inj ev;exact ⟨rfl,rfl⟩
    contradiction
  obtain ⟨ml,mr⟩ := active_cut (cert.directions b) mc
    (Finset.subset_union_right (s₁ := I.points ∪ xs.toFinset))
  have test := suite.2.2.2.1 _ ml _ mr _
    (active_packet (Finset.subset_union_right.trans Finset.subset_union_left) mq)
  simp [Above,ev,strictlyAbove_eq_decide_at match_ test]

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
