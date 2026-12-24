module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Reload
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Budget
import Mathlib.Tactic

/-! Use the start of the opposite scan as the final pair approached by this scan. The terminal keys are only read if that endpoint is inverted too. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

variable {v r : State} {far : Word}

theorem active_args (x : CopyMem) (v r : State) (z : SiteData) (far : Word) :
    let s := active x v r z far
    bankRegs s 0 = .ptr z.addr ∧ bankRegs s 10 = bankRegs r 6 ∧
    bankRegs s 11 = bankRegs r 8 ∧ bankRegs s 14 = far ∧
    (∀ q, At v q → At s q) := by
  intro s
  simp (disch := apply Fusion.slots_ne;decide) [active,s,At,Exact.Query.loaded,
    bankRegs,Fusion.reg_saved,high,Store.put]

theorem reverse_start {A : Finset Point} {x : ℝ} {l j : Point}
    (st : Starts back A x l j) : Inward.Ends (!back) A x j l := by
  cases back
  · exact ⟨st.1,lt_of_neg_lt_neg st.2.2,le_of_neg_le_neg st.2.1⟩
  exact ⟨st.1,neg_lt_neg st.2.2,neg_le_neg st.2.1⟩

theorem far_args {i o : Point → Loc} {x y : ℝ}
    (one : AtStart w τ back x i o v) (two : far = .nil → AtStart w τ (!back) y i o r)
    (base : CopyMem) (z : SiteData) :
    let s := active base v r z far
    ∃ a d c k, Starts (!back) (oldInner w τ) x a d ∧ Starts (!back) (edited w τ) x c k ∧
      At s ⟨i a,i d,o c,o k⟩ ∧
      (bankRegs s 14 = .nil → ∃ l j u m, Inward.Ends (!back) (oldInner w τ) y l j ∧
        Inward.Ends (!back) (edited w τ) y u m ∧
        bankRegs s 10 = .ptr (i j).cache ∧ bankRegs s 11 = .ptr (o m).cache) := by
  intro s
  obtain ⟨_,first,second,bit,keep⟩ := active_args base v r z far
  obtain ⟨a,d,c,k,inner,outer,regs⟩ := one
  refine ⟨a,d,c,k,inner,outer,keep _ regs,?_⟩
  intro nil
  obtain ⟨j,l,m,u,left,right,at_⟩ := two (bit.symm.trans nil)
  rw [Bool.not_not] at left right
  exact ⟨l,j,u,m,reverse_start left,reverse_start right,first.trans at_.1.1,second.trans at_.1.2.2.1⟩

def Needs (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (back : Bool) (x y : ℝ) (s : State) : Prop :=
  Inward.Input w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b)
    (oldInner w τ) (edited w τ) x y s

theorem input {i o : Point → Loc} (a : Enclosed w t) (path : Route w τ i o)
    (level : Slab τ (frontSource w.post))
    (signs : Contact.Signs τ (w.data.lane (!b)) (w.data.lane b))
    (e g : End w τ) (width : axis (!back) e.point.1 < axis (!back) g.point.1)
    (span : InnerSpan (UpperChain (oldInner w τ)) g.point.1 ∧
      InnerSpan (UpperChain (edited w τ)) g.point.1)
    (span' : InnerSpan (UpperChain (oldInner w τ)) e.point.1 ∧
      InnerSpan (UpperChain (edited w τ)) e.point.1)
    (near : (if back then z.hi else z.lo).matches τ back e)
    (other : (if (!back) then z.hi else z.lo).matches τ (!back) g)
    (hit : roof (UpperChain (edited w τ)) e.point.1 < e.point.2)
    (stop : far = .nil ↔ roof (UpperChain (edited w τ)) g.point.1 < g.point.2)
    (first : Located w τ z back v) (last : far = .nil → Located w τ z (!back) r) :
    Needs w τ back e.point.1 g.point.1 (active (staged t w.a.pivot) v r z far) := by
  have sub : Contains w.ext w.ext := fun _ _ p => p
  have top := (front_pinned w.post sub (!b)).caches
  have bottom := (front_pinned w.post sub b).caches
  have rev : axis (!(!back)) g.point.1 < axis (!(!back)) e.point.1 := by
    cases back <;> simp [axis] at width ⊢ <;> exact width
  rw [height e] at hit
  rw [height g] at stop
  have args := active_args (staged t w.a.pivot) v r z far
  exact ⟨signs,top,bottom,⟨level.fr.gp,level.fr.dis,upperVertices_subset _⟩,a.includes_ext,
    width,hit,by rw [args.2.2.2.1];exact stop,span.1,span.2,i,o,path.inner _,path.outer _,
    far_args (first i o path e near _ span width) (fun h => last h i o path g other _ span' rev)
      _ z⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
