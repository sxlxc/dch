module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Enclosed
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Search
import Mathlib.Tactic

/-! A successful directed scan determines a single physical cut. Its
output keeps the four contact registers ready for the endpoint update. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open ColumnRay TwoPhaseEngine TwoPhaseEngine.Contact
open PerturbCmp PhysMergerStep Overlay Filter MergerBands
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {n : ℕ}

def Trimmed (w : Work root I J K G u b flip p xs h f src out) (z y : SiteData)
    (back : Bool) (s : State) (n : ℕ) :=
  ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (q : Exact.Query),
      let x := firstX back i j
      let last := lastX back i j
      axis (!back) e.point.1 ∈ Set.Ioc (axis (!back) x) (axis (!back) last) ∧
      Inward.Before (!back) (oldInner w τ) (edited w τ) x e.point.1 ∧
      Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q ∧
      y.inner.map (Loc.eval τ) = Trim.band (!back) (oldInner w τ) e.point.1 last ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) (!back)
        i.point.1 j.point.1 x e.point.1 xs.length (z.inner.length - y.inner.length) ∧
      n ≤ Inward.charge (!back) * Inward.count (!back) (oldInner w τ) (edited w τ) x e.point.1

private theorem keep_at {q : Exact.Query} (keep : Trim.Keep s v) (at_ : At s q) : At v q := by
  obtain ⟨⟨i,j,k,l⟩,nil⟩ := at_
  have reg (m : Fin 32) (a : laneReg m ≠ laneReg 16) (d : laneReg m ≠ laneReg 17) :
      bankRegs v m = bankRegs s m := keep _ a d
  exact ⟨⟨(reg 6 (by decide) (by decide)).trans i,(reg 7 (by decide) (by decide)).trans j,
    (reg 8 (by decide) (by decide)).trans k,(reg 9 (by decide) (by decide)).trans l⟩,
    (reg 15 (by decide) (by decide)).trans nil⟩

theorem Scanned.choice (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hit : bankRegs s 6 ≠ .nil) :
    ∃ vs, Trim.Choice z (!back) s vs ∧
      ∀ (v : State) (y : SiteData), Trim.Keep s v → y.inner = vs → Trimmed w z y back v n := by
  have all := scan.and (a.contact_choice mem)
  have exists_ : ∃ vs, Trim.Choice z (!back) s vs := by
    obtain ⟨_,⟨exec,choose⟩,_,_,_,_,_,_,order,_⟩ := (all.and w.ordered).exists
    obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
    obtain ⟨_,result,_⟩ := exec i j lo hi
    rcases result.result with nil|⟨e,q,rfl,res⟩
    · exact (hit nil.1).elim
    obtain ⟨vs,cut,_⟩ := choose i j lo hi back e s q result.range res
    exact ⟨_,cut⟩
  obtain ⟨vs,cut⟩ := exists_
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have unique := Trim.cache_unique graph (a.stationary mem).inner
  refine ⟨vs,cut,?_⟩
  intro v y keep inner
  filter_upwards [all] with τ data
  intro i j lo hi
  obtain ⟨_,result,cost,le⟩ := data.1 i j lo hi
  rcases result.result with nil|⟨e,q,rfl,res⟩
  · exact (hit nil.1).elim
  obtain ⟨vs',cut',shape,count⟩ := data.2 i j lo hi back e s q result.range res
  rw [←cut.unique cut' unique,←inner] at shape count
  exact ⟨e,q,result.range,result.above,{res with bank := keep_at keep res.bank},
    shape,⟨cost.packet,count,cost.credit⟩,le⟩

theorem Trimmed.time (done : Trimmed w z y back s n) (mem : z ∈ stream false w.hist) :
    n ≤ Inward.charge (!back) * (z.inner.length - y.inner.length + xs.length + 1) := by
  obtain ⟨_,ok,_,_,_,_,_,_,order,_⟩ := (done.and w.ordered).exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨_,_,_,_,_,_,budget,le⟩ := ok i j lo hi
  exact le.trans (Nat.mul_le_mul_left _ budget.bound)

theorem contains_after (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (same : s.heap = t.heap)
    (change : Trim.Change s v z y (!back) (.ptr a.left.addr) (.ptr a.right.addr)) :
    Contains w.ext v.heap := by
  rcases change with ⟨hp,_⟩|⟨_,_,_,_,sp,_,res⟩
  · rw [hp,same];exact a.includes_ext
  obtain ⟨_,_,_,frame,keys,_⟩ := a.frame
  have mz : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  intro i row rd
  have ext : i ∈ w.ext ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
  have off : i ∉ z.ids := fun m => frame.sep i
    (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨z,mz,m⟩))) ext
  exact res.outside sp off (same.symm ▸ a.includes_ext i row rd)

theorem Scanned.dispatch_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hp : s.heap = t.heap) (head : bankRegs s 0 = .ptr z.addr)
    (hit : bankRegs s 6 ≠ .nil)
    (open_ : bankRegs s 7 ≠ .ptr (Trim.bound z (!back)).vertex.cache → z.closed = false) :
    ∃ left right, w.sites = left ++ z::right ∧
    ∃ v k y, (Trim.dispatch (!back)).Runs s v k s.size ∧
      Hardware.Audited (Trim.dispatch (!back)) s v k s.size ∧
      Trim.Keep s v ∧ bankRegs v 0 = .ptr z.addr ∧
      Trim.Change s v z y (!back) (.ptr a.left.addr) (.ptr a.right.addr) ∧
      StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr) ∧
      Worklist v.heap (left ++ y::right) ∧ ((left ++ y::right).flatMap SiteData.ids).Nodup ∧
      Contains w.ext v.heap ∧ Trimmed w z y back v n ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (left ++ y::right) ≤ archiveReserve w.sites + 7 := by
  obtain ⟨vs,cut,done⟩ := scan.choice a mem hit
  obtain ⟨left,right,shape,v,k,y,go,audit,keep,_,inner,change,pay,work,nd,bill⟩ :=
    a.dispatch_runs mem hp head cut open_
  have key : bankRegs v 0 = bankRegs s 0 := keep (laneReg 0) (by decide) (by decide)
  exact ⟨left,right,shape,v,k,y,go,audit,keep,key.trans head,change,pay,work,nd,
    contains_after a mem hp change,done v y keep inner,bill⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
