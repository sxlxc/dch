module
public import DCH.Unified.Merger.ColumnRay.MeetGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

structure Ready (s : StoreCol) (v : Window) (phi : ℕ) (o f : Rows) : Prop where
  tree : Padded s v.all phi o
  heap : s.heap = o ∪ f
  sep : o.Disjoint f
  loc : ∀ a ∈ v.all, Locator f a

structure Bracket (τ : Params) (v : Window) (z : Point) : Prop where
  sorted : v.all.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1)
  left : (v.l.eval τ).1 ≤ z.1
  right : z.1 < (v.r.eval τ).1

variable {s : StoreCol} {v : Window} {w : Bool} {q : Query} {phi : ℕ} {o f : Rows}
  {τ : Params} {z : Point} {u : Loc}

theorem Bracket.partition (h : Bracket τ v z)
    (geo : if w then q.c.eval τ = z else Intersection q τ z)
    (signs : ∀ a ∈ v.all, XSign w q τ a) : Partition (test w q) v.left v.right := by
  obtain ⟨l,r,_⟩ := List.pairwise_append.mp h.sorted
  constructor
  · intro a m
    apply (test_iff geo (signs a (List.mem_append_left _ m))).mpr
    rcases List.mem_append.mp m with ma|ma
    · exact ((List.pairwise_append.mp l).2.2 a ma _ (List.mem_singleton_self _)).le.trans h.left
    rw [List.mem_singleton.mp ma];exact h.left
  intro a m
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,test_iff geo (signs a (List.mem_append_right _ m))]
  rcases List.mem_cons.mp m with rfl|ma
  · exact h.right.not_ge
  exact (h.right.trans ((List.pairwise_cons.mp r).1 a ma)).not_ge

theorem endpoint_loc (h : Input s v w q phi o f) : Locator f v.l ∧ Locator f v.r :=
  ⟨h.loc _ (by simp [Window.all,Window.left]),h.loc _ (by simp [Window.all,Window.right])⟩

/-- Point queries use the existing port 28. The four saved arguments can
alias, so both types of query share one exact search program. -/
def pointLoad : Step R_tp 10 := .seqList [
  .copy (port 28) (high 6),.copy (port 28) (high 7),
  .copy (port 28) (high 8),.copy (port 28) (high 9)]

theorem pointLoad_runs (base : Ready s v phi o f) (ptr : (low s).reg 28 = .ptr u.cache)
    (ca : Shadow.Cache f u) (h : Bracket τ v (u.eval τ))
    (signs : ∀ a ∈ v.all, XSign true (point u) τ a) :
    ∃ t, (pointLoad.toRoutine (port 27)).Runs s t 7 s.size ∧ Input t v true (point u) phi o f ∧
      bankRegs t 10 = bankRegs s 10 ∧ bankRegs t 11 = bankRegs s 11 := by
  let t := (((s.put (high 6) (.ptr u.cache)).put (high 7) (.ptr u.cache)).put
    (high 8) (.ptr u.cache)).put (high 9) (.ptr u.cache)
  rw [Fusion.reg_low] at ptr
  have ex : pointLoad.exec s = some t := by
    simp [pointLoad,Step.exec,Step.seqList,t,Store.put,high,Fusion.separate,ptr]
  have lowEq : (low t).reg = (low s).reg := by
    funext i;simp [Fusion.reg_low,t,Store.put,high,Fusion.separate]
  have tagged : SymbolicApply.TaggedPointRow f u.cache u.point := ⟨_,ca,rfl,rfl,rfl⟩
  have keep (i : Fin 32) (hi : 10 ≤ i.val) : bankRegs t i = bankRegs s i := by
    change t.reg (high i) = s.reg (high i)
    simp (disch := apply high_ne;omega) [t,Store.put]
  refine ⟨_,(Step.sound _ _ ex).1,⟨?_,base.heap,base.sep,?_,⟨tagged,tagged,tagged,tagged⟩,
    base.loc,h.partition rfl signs⟩,keep 10 (by decide),keep 11 (by decide)⟩
  · unfold Padded;simp (disch := decide) only [lowEq,keep];exact base.tree
  simp (disch := apply Fusion.slots_ne;decide) only [Query.loaded,bankRegs,Fusion.reg_saved,
    high,t,Store.put,Function.update_self,Function.update_of_ne,point,and_self]

end DCH.Unified.Merger.ColumnRay.Exact
