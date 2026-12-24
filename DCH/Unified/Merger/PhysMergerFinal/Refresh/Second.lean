module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Installed
import Mathlib.Tactic

/-! Two directed contacts delimit a single residual interval. The second cut uses the shorter physical splitter left by the first. -/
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

variable {k : ℕ} {r : State} {x : SiteData}

def PairAt (w : Work root I J K G u b flip p xs h f src out) (z y x : SiteData)
    (s r : State) (n k : ℕ) (τ : Params) (i j : End w τ) :=
    ∃ (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (q : Exact.Query),
      e.point.1 ∈ Set.Ioc i.point.1 j.point.1 ∧
      Inward.Before true (oldInner w τ) (edited w τ) i.point.1 e.point.1 ∧
      Contact.Result w.ext true τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q ∧
      y.lo.matches τ false (.equality e) ∧
      y.inner.map (Loc.eval τ) = Trim.band true (oldInner w τ) e.point.1 j.point.1 ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) true
        i.point.1 j.point.1 i.point.1 e.point.1 xs.length (z.inner.length - y.inner.length) ∧
      n ≤ Inward.charge true * Inward.count true (oldInner w τ) (edited w τ) i.point.1 e.point.1 ∧
    ∃ (d : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (p : Exact.Query),
      d.point.1 ∈ Set.Ico i.point.1 j.point.1 ∧
      Inward.Before false (oldInner w τ) (edited w τ) j.point.1 d.point.1 ∧
      Contact.Result w.ext false τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) d r p ∧
      e.point.1 ≤ d.point.1 ∧
      x.inner.map (Loc.eval τ) = Trim.band false (oldInner w τ) d.point.1 e.point.1 ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) false
        i.point.1 j.point.1 j.point.1 d.point.1 xs.length (y.inner.length - x.inner.length) ∧
      k ≤ Inward.charge false * Inward.count false (oldInner w τ) (edited w τ) j.point.1 d.point.1

structure Second (w : Work root I J K G u b flip p xs h f src out) (z y x : SiteData)
    (s r : State) (n k : ℕ) : Prop where
  first : Installed w z y false s n
  current : ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    PairAt w z y x s r n k τ i j

private theorem dominates {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
    (res : Contact.Result w.ext wall τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q) :
    roof (UpperChain (oldInner w τ)) e.point.1 ≤ roof (UpperChain (edited w τ)) e.point.1 := by
  rw [←e.height]
  exact (closure_iff_roof.mp ((convex_upperClosure _).segment_subset
    res.facing.1.1 res.facing.2.1.1 res.along)).2

theorem Installed.otherHit (first : Installed w z y false s n)
    (second : Scanned w z true v k) (mem : z ∈ stream false w.hist) :
    bankRegs v 6 ≠ .nil := by
  obtain ⟨τ,⟨one,two⟩,_,_,_,_,_,_,order,_⟩ := ((first.current.and second).and w.ordered).exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨e,_,span,_,res,_⟩ := one i j lo hi
  obtain ⟨_,ans,_⟩ := two i j lo hi
  rcases ans.result with ⟨_,_,all⟩|⟨_,_,_,hit⟩
  · have bad := all (axis (!true) e.point.1) ⟨neg_le_neg span.2,neg_le_neg span.1.le⟩
    rw [Inward.reflected_roof,Inward.reflected_roof] at bad
    exact (bad.not_ge (dominates res)).elim
  rw [hit.bank.1.1]
  simp

private theorem ordered {i a : ℝ}
    {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
    (res : Contact.Result w.ext false τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q)
    (start : roof (UpperChain (edited w τ)) i < roof (UpperChain (oldInner w τ)) i)
    (low : i ≤ e.point.1) (prev : Inward.Before true (oldInner w τ) (edited w τ) i a) :
    a ≤ e.point.1 := by
  have rev := dominates res
  rcases low.eq_or_lt with eq|lt
  · exact (start.not_ge (eq.symm ▸ rev)).elim
  by_contra! bad
  have lt' := prev (axis true e.point.1) ⟨lt,bad⟩
  rw [Inward.reflected_roof,Inward.reflected_roof] at lt'
  exact lt'.not_ge rev

private theorem retain {q : Exact.Query} (keep : Trim.Keep s v) (at_ : At s q) : At v q := by
  obtain ⟨⟨i,j,k,l⟩,nil⟩ := at_
  have reg (m : Fin 32) (a : laneReg m ≠ laneReg 16) (d : laneReg m ≠ laneReg 17) :
      bankRegs v m = bankRegs s m := keep _ a d
  exact ⟨⟨(reg 6 (by decide) (by decide)).trans i,(reg 7 (by decide) (by decide)).trans j,
    (reg 8 (by decide) (by decide)).trans k,(reg 9 (by decide) (by decide)).trans l⟩,
    (reg 15 (by decide) (by decide)).trans nil⟩

theorem Installed.nextChoice (first : Installed w z y false s n)
    (second : Scanned w z true v k) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (sub : y.inner.Sublist z.inner)
    (lost : w.Decides z false .nil) :
    ∃ vs, Trim.Choice y false v vs ∧ ∀ (r : State) (x : SiteData),
      Trim.Keep v r → x.inner = vs → Second w z y x s r n k := by
  have same : y.hi = z.hi := first.other
  have hit := first.otherHit second mem
  have sub' : y.inner ⊆ w.data.lane (!b) := by
    rw [w.post.model.other];exact fun _ m => (a.stationary mem).inner.subset (sub.subset m)
  have all : ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
      ∃ vs, Trim.Choice y false v vs ∧ ∀ (r : State) (x : SiteData),
        Trim.Keep v r → x.inner = vs → PairAt w z y x s r n k τ i j := by
    filter_upwards [first.current,second,w.ordered,lost] with τ one two data bit
    intro i j lo hi
    obtain ⟨e,q,span,above,res,newLo,shape,budget,price⟩ := one i j lo hi
    obtain ⟨_,ans,cost,bound⟩ := two i j lo hi
    rcases ans.result with ⟨nil,_⟩|⟨d,p,rfl,found⟩
    · exact (hit nil).elim
    have range : d.point.1 ∈ Set.Ico i.point.1 j.point.1 :=
      ⟨neg_le_neg_iff.mp ans.range.2,neg_lt_neg_iff.mp ans.range.1⟩
    have start := (bit.2 i lo).1.mp rfl
    rw [Launch.height i] at start
    have ord := ordered (a:=e.point.1) found start range.1 above
    have old : (Trim.bound z false).matches τ (!false) j := hi
    have eq : Trim.bound y false = Trim.bound z false := same
    have vertex := Work.bound_mem mem data.choose.toSlab old
    have ctx := data.choose
    obtain ⟨vs,cut,shape',count⟩ := Trim.choice (z:=y) (i:=j) (y:=e.point.1)
      found (ctx.chains _).order w.stationary_unique sub' (eq.symm ▸ vertex)
        (eq.symm ▸ old) shape ans.range.1 (neg_le_neg ord)
    refine ⟨vs,cut,?_⟩
    intro r x keep inner
    rw [←inner] at shape' count
    exact ⟨e,q,span,above,res,newLo,shape,budget,price,d,p,range,ans.above,
      {found with bank := retain keep found.bank},ord,shape',⟨cost.packet,count,cost.credit⟩,bound⟩
  obtain ⟨_,ok,_,_,_,_,_,_,order,_⟩ := (all.and w.ordered).exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨vs,cut,_⟩ := ok i j lo hi
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have unique := (Trim.cache_unique graph (a.stationary mem).inner).sublist (sub.map _)
  refine ⟨vs,cut,?_⟩
  intro r x keep inner
  refine ⟨first,?_⟩
  filter_upwards [all] with τ step
  intro i' j' lo' hi'
  obtain ⟨ws,cut',done⟩ := step i' j' lo' hi'
  exact done r x keep (inner.trans (cut.unique cut' unique))

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
