module
public import DCH.Unified.Merger.ColumnRay.PaddedPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def paddedCut (w : Bool) : Program := .seq (port 27) (saveCore.toRoutine (port 27))
  (.seq (port 27) (guards w) (.seq (port 27) (cut w) (stash.toRoutine (port 27))))

structure Input (s : StoreCol) (v : Window) (w : Bool) (q : Query) (phi : ℕ) (o f : Rows) : Prop where
  tree : Padded s v.all phi o
  heap : s.heap = o ∪ f
  sep : o.Disjoint f
  args : q.loaded s
  ready : q.ready f
  loc : ∀ a ∈ v.all, Locator f a
  part : Partition (test w q) v.left v.right

def Pair (s : StoreCol) (v : Window) (a b : Rows) (p z : ℕ) :=
  PaddedColumnTree (bankRegs s 0) (bankRegs s 29) (bankRegs s 31)
    (bankRegs s 16) (bankRegs s 17) (bankRegs s 18) (bankRegs s 19) v.left p a ∧
  PaddedColumnTree (bankRegs s 2) (bankRegs s 28) (bankRegs s 30)
    (bankRegs s 20) (bankRegs s 21) (bankRegs s 22) (bankRegs s 23) v.right z b

def cost (w : Bool) (i j : ℕ) := toll i j + seekCost w i j + 4*cmpFee w + 80

variable {s : StoreCol} {v : Window} {w : Bool} {q : Query} {phi : ℕ} {o f : Rows}
theorem paddedCut_runs (h : Input s v w q phi o f) :
    ∃ t a b p z k, (paddedCut w).Runs s t k (splitPeak v f) ∧
      t.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧ (a ∪ b).Disjoint f ∧ Pair t v a b p z ∧
      (∀ i : Fin 32, 6 ≤ i.val → i.val < 16 → bankRegs t i = bankRegs s i) ∧
      bankRegs t 26 = .nil ∧
      ∃ i j, i ≤ v.left.length ∧ j ≤ v.right.length ∧
        k + rate_col*(p+z) ≤ rate_col*phi + cost w i j := by
  obtain ⟨g,m,pad,slots,tree⟩ := h.tree.model
  have ps := pieces pad h.part
  obtain ⟨part,ll,rr⟩ := realParts ps
  let l := m.filter (test w q)
  let r := m.filter (otherSide (test w q))
  have de : m = l++r := ps.2.2
  have loc : ∀ u ∈ l++r, Locator f u := by
    rw [←de];exact fun u m => h.loc _ (by rw [pad.parts];simp [m])
  have sort := pad.sorted
  rw [de] at tree sort
  obtain ⟨u,xs,ys,one,hu,ku,c,ex,ey⟩ := saveCore_runs h.heap h.sep tree
  have gs : GuardState q f u := ⟨c.nil,ku.args h.args,included c.heap c.sep⟩
  have read : portsL g u := by
    unfold portsL;unfold KeptSlots at ku
    simp (disch := decide) only [ku];exact slots
  obtain ⟨j,two,hj,west,east,kj⟩ := guards_runs w gs read h.ready (by
    intro u m;apply h.loc;rw [pad.parts];simp at m ⊢;tauto)
  have core : Core j xs ys phi o f := by
    refine ⟨?_,?_,?_,?_,hj.trans c.heap,c.sep⟩
    all_goals simp (disch := decide) only [kj]
    · exact c.model
    · exact c.first
    · exact c.last
    exact c.nil
  have args : q.loaded j := by
    unfold Query.loaded;simp (disch := decide) only [kj];exact gs.args
  obtain ⟨y,a,b,p,z,k,three,hy,ab,df,halves,ky,bill⟩ :=
    cut_runs core ex ey args h.ready loc part sort
  obtain ⟨t,four,ht,split,kt,nil⟩ := storeHalves halves
  have keep : KeptSlots j t := fun i lo hi => (kt i lo hi).trans (ky i (by omega))
  have run := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three four))
  have cap : peak f (l.length+r.length) ≤ splitPeak v f := by
    rw [peak,splitPeak,Window.all,List.length_append];change l.length ≤ _ at ll
    change r.length ≤ _ at rr;omega
  have sy : u.size ≤ splitPeak v f := by
    rw [Store.size,←hj];exact three.input_size.trans cap
  have sj : s.size ≤ splitPeak v f := by rw [Store.size,←hu];exact sy
  refine ⟨t,a,b,p,z,_,run.mono le_rfl (max_le sj (max_le sy
    (max_le cap (three.output_size.trans cap)))),ht.trans hy,ab,df,
    ⟨⟨_,_,ps.1,?_,split.left⟩,⟨_,_,ps.2.1,?_,split.right⟩⟩,
    fun i lo hi => (keep i lo (by omega)).trans ((kj i (.inl hi)).trans (ku i lo (by omega))),
    nil.trans ((ky 26 (by decide)).trans core.nil),l.length,r.length,ll,rr,?_⟩
  · unfold KeptSlots at keep;simp (disch := decide) only [keep];exact west
  · unfold KeptSlots at keep;simp (disch := decide) only [keep];exact east
  unfold cost;omega

end DCH.Unified.Merger.ColumnRay.Exact
