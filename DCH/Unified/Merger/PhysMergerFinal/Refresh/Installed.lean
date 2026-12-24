module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Fixed
import Mathlib.Tactic

/-! After a hit the new descriptor matches the physical intersection at every level. The opposite boundary stays in place. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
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
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)


def NewContact (w : Work root I J K G u b flip p xs h f src out) (e : BoundRec) :=
  e.vertex ∈ w.data.lane (!b) ∧ e.kind = .equality ∧ ∀ l ∈ e.line,
    l.a ∈ w.data.lane b ∧ l.b ∈ w.data.lane b ∧ l.hitA = none ∧ l.hitB = none ∧ l.route = none

theorem newContact (done : Loaded w back s q) (z : SiteData) (l : Line) :
    NewContact w (boundary (update z back l q) back) := by
  have here : source q back ∈ w.data.lane (!b) := by
    cases back
    · exact done.2.2.1
    exact done.2.1
  have eq : boundary (update z back l q) back = bound q back l (boundary z back) := by
    cases back <;> rfl
  rw [eq]
  refine ⟨here,rfl,?_⟩
  intro d m
  cases Option.some.inj m
  exact ⟨done.2.2.2.1,done.2.2.2.2,rfl,rfl,rfl⟩

structure Installed (w : Work root I J K G u b flip p xs h f src out) (z y : SiteData)
    (back : Bool) (s : State) (n : ℕ) : Prop where
  other : boundary y (!back) = boundary z (!back)
  contact : NewContact w (boundary y back)
  current : ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (q : Exact.Query),
      let x := firstX back i j
      let last := lastX back i j
      axis (!back) e.point.1 ∈ Set.Ioc (axis (!back) x) (axis (!back) last) ∧
      Inward.Before (!back) (oldInner w τ) (edited w τ) x e.point.1 ∧
      Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q ∧
      (boundary y back).matches τ back (.equality e) ∧
      y.inner.map (Loc.eval τ) = Trim.band (!back) (oldInner w τ) e.point.1 last ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) (!back)
        i.point.1 j.point.1 x e.point.1 xs.length (z.inner.length - y.inner.length) ∧
      n ≤ Inward.charge (!back) * Inward.count (!back) (oldInner w τ) (edited w τ) x e.point.1

theorem preserve_result {T S : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
    {f : Heap} {first last : List Loc} {east : Bool}
    (result : Contact.Result f east τ first last T e s q) (bank : saved v = saved s) :
    Contact.Result f east τ first last T e v q := by
  have eq : bankRegs v = bankRegs s := funext (fun i => congrFun bank (laneReg i))
  exact {result with bank := ⟨Exact.Query.keep result.bank.1 eq,(congrFun eq 15).trans result.bank.2⟩}

theorem installed (done : Trimmed w z y back s n) (load : Loaded w back s q)
    (bank : saved v = saved s) (low : y.lo = z.lo) (high : y.hi = z.hi) (l : Line) :
    Installed w z (update y back l q) back v n := by
  constructor
  · cases back
    · exact high
    exact low
  · exact newContact load y l
  filter_upwards [done] with τ step
  intro i j lo hi
  obtain ⟨e,r,range,above,res,items,budget,cost⟩ := step i j lo hi
  have other : Loaded w back s r := ⟨res.bank,res.first.1,res.first.2,res.second⟩
  obtain rfl := load.unique other
  refine ⟨e,q,range,above,preserve_result res bank,correct res y l,?_,?_,cost⟩
  · cases back <;> exact items
  cases back <;> exact budget

theorem stable {p u : Word} (change : Trim.Change s v z y (!back) p u) :
    y.addr = z.addr ∧ y.lo = z.lo ∧ y.hi = z.hi := by
  rcases change with ⟨_,rfl⟩|⟨_,_,_,_,_,_,res⟩
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨res.unchanged.1,res.unchanged.2.1,res.unchanged.2.2.1⟩

theorem outside (a : Enclosed w t) (mem : z ∈ stream false w.hist) (q : Exact.Query)
    (l : Line) (link : (boundary z back).line = some l)
    (inc : Contains w.ext s.heap) (low : y.lo = z.lo) (high : y.hi = z.hi) :
    Contains w.ext (write s.heap y back l q) := by
  obtain ⟨_,_,_,frame,keys,_⟩ := a.frame
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  intro i row rd
  have ext : i ∈ w.ext ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
  have off : i ∉ z.ids := fun m => frame.sep i
    (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨z,mz,m⟩))) ext
  have ne : i ≠ (boundary y back).addr := by
    cases back
    · exact fun eq => off (by simp [SiteData.ids,←low,show i = y.lo.addr from eq])
    exact fun eq => off (by simp [SiteData.ids,←high,show i = y.hi.addr from eq])
  have diff : i ≠ l.addr := by
    intro eq
    apply off
    cases back <;> simp [DisjointCoreFront.boundary] at link <;> simp [SiteData.ids,link,eq]
  exact (away ne diff).trans (inc _ _ rd)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
