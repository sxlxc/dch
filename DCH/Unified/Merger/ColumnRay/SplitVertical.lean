module
public import DCH.Unified.Merger.ColumnRay.Vertical
public import DCH.Unified.Merger.ColumnRay.Bank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp SymbolicApply Overlay
def saveQuery : Step R_tp 10 := .copy (port 28) (high 10)
def loadQuery : Step R_tp 10 := .seqList [
  .copy (high 10) (port 24),.copy (high 31) (port 31),.copy (high 28) (port 28)]
def evaluateRoof : Program := .seq (port 27) (loadQuery.toRoutine (port 27)) (embed roofTest)
def testVerticalRoutine : Program := .seq (port 27) (saveQuery.toRoutine (port 27))
  (.seq (port 27) splitRoutine evaluateRoof)

variable {τ : Params} {v : Window} {a b w : Loc} {U : Finset Point}
  {s : StoreCol} {phi q z : ℕ} {o f l r : Rows}

theorem evaluateRoof_runs (heap : s.heap = l ∪ r ∪ f) (dl : l.Disjoint r) (df : (l ∪ r).Disjoint f)
    (pair : Pair (bankRegs s) v l r q z) (wc : bankRegs s 10 = .ptr w.cache)
    (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point) (ca : Shadow.Cache f w) :
    ∃ t, evaluateRoof.Runs s t (23+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      Pair (bankRegs t) v l r q z ∧ (low t).reg 14 = Shadow.bit (aboveBit a b w) := by
  obtain ⟨i,ri,pi,li,fi⟩ := pair.leftItem
  obtain ⟨j,rj,pj,lj,fj⟩ := pair.rightItem
  let y := ((s.put (port 24) (s.reg (high 10))).put (port 31) (s.reg (high 31))).put
    (port 28) (s.reg (high 28))
  have prep : (loadQuery.toRoutine (port 27)).Runs s y 5 s.size :=
    (Step.sound _ _ (by simp [loadQuery,Step.seqList,Step.exec,Store.put,high,y,apart])).1
  have saved' : saved y = saved s := by
    funext i
    change y.reg (slot i) = s.reg (slot i)
    simp [y,Store.put,apart]
  have left : (low y).reg 31 = .ptr i := by
    rw [Fusion.reg_low];simp only [y,Store.put,Function.update_of_ne
      (Fusion.ports (i:=31) (j:=28) (by decide)),Function.update_self];exact pi
  have query : (low y).reg 24 = .ptr w.cache := by
    rw [Fusion.reg_low];simp only [y,Store.put,Function.update_of_ne
      (Fusion.ports (i:=24) (j:=28) (by decide)),Function.update_of_ne
      (Fusion.ports (i:=24) (j:=31) (by decide)),Function.update_self];exact wc
  have leftRead : s.heap.lookup i = some ri := by
    rw [heap];exact lookup_union_owned (lookup_union_owned li)
  have rightRead : s.heap.lookup j = some rj := by
    rw [heap];exact lookup_union_owned (included (o:=l) (f:=r) rfl dl _ _ lj)
  obtain ⟨u,run,hu,bit,_⟩ := roofRead_runs (s:=low y) left pj query leftRead rightRead
    fi fj heap df cover ta tb ca
  obtain ⟨t,go,out,keep⟩ := embed_runs (s:=y) run
  refine ⟨_,(Routine.seq_runs (port 27) prep go).mono (by omega)
    (by change max s.size s.size ≤ _;omega),(congrArg Store.heap out).trans hu,?_,by rw [out];exact bit⟩
  have eq : bankRegs t = bankRegs s := funext fun _ => congrFun (keep.trans saved') _
  rwa [eq]

/-- Destructive query. The output pair is already split for the two children.
The cache is saved across the tree call in slot 10. -/
theorem testVerticalRoutine_runs (input : Input (low s) v w phi o f) (h : Brackets τ v w)
    (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point)
    (edge : (⟨a.eval τ,b.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (lt : (a.eval τ).1 < (b.eval τ).1)
    (span : (w.eval τ).1 ∈ Set.Icc (a.eval τ).1 (b.eval τ).1)
    (sign : Perturb.HasSign (decidePred polyOrient ![a.point,b.point,w.point])
      (orientReal (a.eval τ) (b.eval τ) (w.eval τ)))
    (ne : (w.eval τ).2 ≠ roof (UpperChain U) (w.eval τ).1) :
    ∃ t l r q z k, testVerticalRoutine.Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Pair (bankRegs t) v l r q z ∧
      k + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + C_col_split + 26 + aboveCode.cost ∧
      ((low t).reg 14 = .nil ↔ (w.eval τ).2 < roof (UpperChain U) (w.eval τ).1) ∧
      ((low t).reg 14 = .scalar 1 ↔ roof (UpperChain U) (w.eval τ).1 < (w.eval τ).2) ∧
      ∀ arr : ColumnArray (UpperChain U), arr.Valid (w.eval τ).1 →
        (arr.vertical (w.eval τ).1).2 = roof (UpperChain U) (w.eval τ).1 := by
  let u := s.put (high 10) (s.reg (port 28))
  have prep : (saveQuery.toRoutine (port 27)).Runs s u 1 s.size := (Step.sound _ _ rfl).1
  have same : low u = low s := by
    have reg : (low u).reg = (low s).reg := by
      funext i;simp [Fusion.reg_low,u,Store.put,high,Fusion.separate]
    exact congrArg (fun g => (⟨g,s.heap⟩ : Splitter.Mem)) reg
  obtain ⟨y,l,r,q,z,k,go,heap,dl,df,pair,ptr,_,cost⟩ :=
    splitRoutine_runs (s:=u) (o:=o) (phi:=phi) (f:=f) (by rw [same];exact input) h
  have pivot : bankRegs y 10 = .ptr w.cache := by
    rw [ptr];change u.reg (high 10) = _
    simp [u,Store.put];exact input.ptr
  obtain ⟨t,run,ht,out,bit⟩ := evaluateRoof_runs heap dl df pair pivot cover ta tb input.cache
  have full := Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) go run)
  have le : s.size ≤ splitPeak v f := go.input_size
  refine ⟨_,_,_,_,_,_,full.mono le_rfl (max_le le (max_le le_rfl go.output_size)),
    ht.trans heap,dl,df,out,by omega,?_⟩
  have sort := upperChain_increasing U
  have g : Overlay.Graph (edges (UpperChain U))
      ((w.eval τ).1,edgeHeight (a.eval τ) (b.eval τ) (w.eval τ).1) := ⟨_,edge,span,rfl⟩
  obtain ⟨sp,height⟩ := (graph_roof sort _).mp g
  have spec := aboveBit_spec lt sign
  dsimp only at height sp
  rw [height] at spec
  rw [bit]
  have strict := ne.lt_or_gt
  refine ⟨?_,?_,?_⟩
  · cases e : aboveBit a b w <;> simp [Shadow.bit,e] at spec ⊢ <;> grind
  · cases e : aboveBit a b w <;> simp [Shadow.bit,e] at spec ⊢ <;> grind
  intro arr valid
  simpa only [arr.vertical_x] using ((graph_roof sort _).mp (arr.vertical_on sort valid sp)).2

end DCH.Unified.Merger.ColumnRay
