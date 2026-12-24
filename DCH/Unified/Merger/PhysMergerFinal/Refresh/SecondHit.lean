module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.FrameHit
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Second
import Mathlib.Tactic

/-! Repair the far endpoint of the already shortened splitter. Both descriptors match the contacts and the two repairs preserve all other sites. -/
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

def InstalledAt (w : Work root I J K G u b flip p xs h f src out) (z y x : SiteData)
    (s r : State) (n k : ℕ) (τ : Params) (i j : End w τ) :=
    ∃ (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (q : Exact.Query),
      e.point.1 ∈ Set.Ioc i.point.1 j.point.1 ∧
      Inward.Before true (oldInner w τ) (edited w τ) i.point.1 e.point.1 ∧
      Contact.Result w.ext true τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q ∧
      x.lo.matches τ false (.equality e) ∧
      y.inner.map (Loc.eval τ) = Trim.band true (oldInner w τ) e.point.1 j.point.1 ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) true
        i.point.1 j.point.1 i.point.1 e.point.1 xs.length (z.inner.length - y.inner.length) ∧
      n ≤ Inward.charge true * Inward.count true (oldInner w τ) (edited w τ) i.point.1 e.point.1 ∧
    ∃ (d : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (p : Exact.Query),
      d.point.1 ∈ Set.Ico i.point.1 j.point.1 ∧
      Inward.Before false (oldInner w τ) (edited w τ) j.point.1 d.point.1 ∧
      Contact.Result w.ext false τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) d r p ∧
      x.hi.matches τ true (.equality d) ∧
      e.point.1 ≤ d.point.1 ∧
      x.inner.map (Loc.eval τ) = Trim.band false (oldInner w τ) d.point.1 e.point.1 ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) false
        i.point.1 j.point.1 j.point.1 d.point.1 xs.length (y.inner.length - x.inner.length) ∧
      k ≤ Inward.charge false * Inward.count false (oldInner w τ) (edited w τ) j.point.1 d.point.1

structure InstalledBoth (w : Work root I J K G u b flip p xs h f src out) (z y x : SiteData)
    (s r : State) (n k : ℕ) : Prop where
  first : Installed w z y false s n
  low : x.lo = y.lo
  contact : NewContact w x.hi
  current : ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    InstalledAt w z y x s r n k τ i j

theorem second_installed (done : Second w z y x s r n k) (load : Loaded w true r q)
    (bank : saved v = saved r) (low : x.lo = y.lo) (l : Line) :
    InstalledBoth w z y (update x true l q) s v n k := by
  refine ⟨done.first,low,newContact load x l,?_⟩
  filter_upwards [done.current] with τ step
  intro i j lo hi
  obtain ⟨e,q',span,above,hit,left,shape,budget,price,d,p,range,prev,res,ord,items,bud,cost⟩ :=
    step i j lo hi
  have other : Loaded w true r p := ⟨res.bank,res.first.1,res.first.2,res.second⟩
  obtain rfl := load.unique other
  refine ⟨e,q',span,above,hit,?_,shape,budget,price,d,q,range,prev,preserve_result res bank,
    correct (back:=true) res x l,ord,items,bud,cost⟩
  change x.lo.matches τ false (.equality e)
  rw [low]
  exact left

theorem InstalledBoth.toSecond (both : InstalledBoth w z y x s r n k) :
    Second w z y x s r n k := by
  refine ⟨both.first,?_⟩
  filter_upwards [both.current] with τ step
  intro i j lo hi
  obtain ⟨e,q',span,above,hit,left,shape,budget,price,d,p,range,prev,res,_,ord,items,bud,cost⟩ :=
    step i j lo hi
  rw [both.low] at left
  exact ⟨e,q',span,above,hit,left,shape,budget,price,d,p,range,prev,res,ord,items,bud,cost⟩

structure RepairedSecond (a : Enclosed w t) (pre : List SiteData) (z y x : SiteData)
    (post : List SiteData) (o v r : State) (n m j : ℕ) : Prop
    extends RepairFrame a pre y x post true v r j where
  installed : InstalledBoth w z y x o r n m

variable {pre post : List SiteData} {o : State} {m : ℕ}

theorem hitSecond_runs {a : Enclosed w t}
    (first : RepairedIn a pre z y post false s o n k)
    (second : Scanned w z true v m)
    (mem : z ∈ stream false w.hist) (lost : w.Decides z false .nil)
    (hp : v.heap = o.heap) (head : bankRegs v 0 = .ptr z.addr) :
    ∃ r j x, (onHitAny (!b) true).Runs v r j (v.size + 2*y.inner.length + 9) ∧
      RepairedSecond a pre z y x post o v r n m j := by
  obtain ⟨vs,cut,done⟩ := first.installed.nextChoice second a mem first.sublist lost
  obtain ⟨orig,_,original⟩ := second.choice a mem (first.installed.otherHit second mem)
  have cur : bankRegs v 0 = .ptr y.addr := by rw [first.addr]; exact head
  obtain ⟨r,j,x,go,frame,both⟩ := repair_runs (pre:=pre) (post:=post) (back:=true)
    (P:=fun x r => InstalledBoth w z y x o r n m)
    a cur cut (hp.symm ▸ first.payload) (hp.symm ▸ first.queue.1) first.queue.2.1
    (hp.symm ▸ first.live) (hp.symm ▸ first.frame) first.off (by
      intro u mid keep inner lo hi
      obtain ⟨q,l,load,link⟩ := fixed mem (original u {z with inner := orig} keep rfl)
      have eq : boundary y true = boundary z true := first.installed.other
      exact ⟨q,l,load,by rw [eq];exact link,fun _ bank =>
        second_installed (done u mid keep inner) load bank lo l⟩)
  exact ⟨r,j,x,go,frame,both⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
