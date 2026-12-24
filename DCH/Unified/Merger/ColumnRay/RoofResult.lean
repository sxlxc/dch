module
public import DCH.Unified.Merger.ColumnRay.QueryInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Overlay
def vertical (w : Bool) : Program :=
  .seq (port 27) (locate w) (.seq (port 27) (sideCode w true) (sideCode w false))
def roofFee (w : Bool) := splitCharge w + sideFee w true + sideFee w false + 2

/-- On contact both weak comparisons return one. Port 18 alone is the
strict inversion test, with nil meaning strictly above. -/
def RoofResult (t : StoreCol) (z : Point) (U : Finset Point) :=
  ((low t).reg 14 = .nil ↔ z.2 < roof (UpperChain U) z.1) ∧
  ((low t).reg 18 = .nil ↔ roof (UpperChain U) z.1 < z.2) ∧
  ((low t).reg 14 = .scalar 1 ∧ (low t).reg 18 = .scalar 1 ↔ z.2 = roof (UpperChain U) z.1) ∧
  ∀ arr : ColumnArray (UpperChain U), arr.Valid z.1 →
    (arr.vertical z.1).2 = roof (UpperChain U) z.1

variable {s t : StoreCol} {v : Window} {w : Bool} {q : Query} {phi : ℕ} {o f : Rows}
  {τ : Params} {z : Point} {U : Finset Point}

theorem roofResult (h : Bracket τ v z)
    (edge : (⟨v.l.eval τ,v.r.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    {sg : Ordering} (sgn : Perturb.HasSign sg (orientReal (v.l.eval τ) (v.r.eval τ) z))
    (lo : (low t).reg 14 = Shadow.bit (Shadow.accepts false sg))
    (hi : (low t).reg 18 = Shadow.bit (Shadow.accepts true sg)) : RoofResult t z U := by
  have sort := upperChain_increasing U
  have g : Overlay.Graph (edges (UpperChain U))
      (z.1,edgeHeight (v.l.eval τ) (v.r.eval τ) z.1) := ⟨_,edge,⟨h.left,h.right.le⟩,rfl⟩
  obtain ⟨sp,height⟩ := (graph_roof sort _).mp g
  dsimp only at height sp
  have lt := h.left.trans_lt h.right
  have pos := sub_pos.mpr lt
  rw [heightSign lt,height] at sgn
  unfold RoofResult;rw [lo,hi]
  refine ⟨?_,?_,?_,?_⟩
  all_goals try
    cases sg <;> simp [Shadow.bit,Shadow.accepts,Perturb.HasSign,mul_pos_iff_of_pos_left pos,
      sub_pos,pos.ne'] at sgn ⊢ <;> first | grind | nlinarith
  intro arr valid
  simpa only [arr.vertical_x] using ((graph_roof sort _).mp (arr.vertical_on sort valid sp)).2

theorem vertical_runs (input : Input s v w q phi o f)
    (h : Bracket τ v z) (geo : if w then q.c.eval τ = z else Intersection q τ z)
    (edge : (⟨v.l.eval τ,v.r.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (sg : SideSign w q τ v.l v.r) :
    ∃ t l r p y k, (vertical w).Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Pair t v l r p y ∧
      k + reserve v.left.length p + reserve v.right.length y ≤
        reserve v.all.length phi + roofFee w ∧ RoofResult t z U := by
  obtain ⟨u,l,r,p,y,k,go,hp,dl,df,pair,keep,pa,pb,bill⟩ := locate_runs input
  have args : q.loaded u := by
    unfold Query.loaded;simp (disch := decide) only [keep];exact input.args
  obtain ⟨a,b⟩ := endpoint_loc input
  obtain ⟨d,one,kd,la,lb,_,highBit⟩ := sideCode_runs w true pa pb a b args input.ready (included hp df)
  obtain ⟨t,two,kt,_,_,bit,lowBit⟩ := sideCode_runs w false la lb a b (Query.keep args kd.bank)
    input.ready (included (kd.heap.trans hp) df)
  have same := kd.trans kt
  have call := Routine.seq_runs (port 27) go (Routine.seq_runs (port 27) one two)
  exact ⟨_,_,_,_,_,_,call.mono le_rfl (max_le le_rfl (max_le go.output_size
    (kd.size.le.trans go.output_size))),same.heap.trans hp,dl,df,pair.keep same.bank,
    by unfold roofFee;omega,roofResult h edge (sign_iff geo sg) lowBit (bit.trans highBit)⟩

end DCH.Unified.Merger.ColumnRay.Exact
