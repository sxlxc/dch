module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Fences
import Mathlib.Tactic

/-! The same execution works for every interpretation of the archived row. The search stops at the first contact or certifies that the entire site reversed. -/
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

def firstX (back : Bool) (i j : End w τ) :=
  if back then j.point.1 else i.point.1

def lastX (back : Bool) (i j : End w τ) :=
  if back then i.point.1 else j.point.1

def Found (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (back : Bool) (x y u : ℝ) (s : State) :=
  Inward.Outcome w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b)
    (oldInner w τ) (edited w τ) (family w τ) x y u s

def Scanned (w : Work root I J K G u b flip p xs h f src out) (z : SiteData)
    (back : Bool) (s : State) (n : ℕ) :=
  ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∃ u, Found w τ back (firstX back i j) (lastX back i j) u s ∧
      Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) (!back)
        i.point.1 j.point.1 (firstX back i j) u xs.length z.inner.length ∧
      n ≤ Inward.charge (!back) * Inward.count (!back) (oldInner w τ) (edited w τ) (firstX back i j) u

theorem inputs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (lost : w.Decides z back .nil) (bit : w.Decides z (!back) far)
    (ready : LocatedPair w z back far v r) :
    ∀ᶠ τ in levels, ∃ i j : End w τ, z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
      Needs w τ back (firstX back i j) (lastX back i j) (active (staged t w.a.pivot) v r z far) := by
  have far_ : ∀ᶠ τ in levels, far = .nil → Located w τ z (!back) r := by
    by_cases eq : far = .nil
    · filter_upwards [ready.2 eq] with τ here using fun _ => here
    filter_upwards with τ using fun h => (eq h).elim
  filter_upwards [w.ordered,lost,bit,ready.1,far_,routes w,Contact.signs (w.data.lane (!b)) (w.data.lane b)]
    with τ data near other low high paths signs
  obtain ⟨e,_,_,_,_,_,order,_⟩ := data
  obtain ⟨i,j,lo,ord,hi,left,right,_⟩ := order.stationary_band mem
  obtain ⟨_,_,path⟩ := paths
  have west := e.fr.domain _ ⟨lo,ord.1.le.trans hi⟩
  have east := e.fr.domain _ ⟨lo.trans ord.1.le,hi⟩
  refine ⟨i,j,left,right,?_⟩
  cases back
  · exact input a path e.toSlab signs i j ord.1 east west left right
      ((near.2 _ left).1.mp rfl) (other.2 _ right).1 low high
  exact input a path e.toSlab signs j i (neg_lt_neg ord.1) west east right left
    ((near.2 _ right).1.mp rfl) (other.2 _ left).1 low high

theorem search_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (lost : w.Decides z back .nil) (bit : w.Decides z (!back) far)
    (ready : LocatedPair w z back far v r) :
    let start := active (staged t w.a.pivot) v r z far
    ∃ s n, (Inward.scan (!back)).Runs start s n t.size ∧ s.heap = t.heap ∧
      bankRegs s 0 = .ptr z.addr ∧ bankRegs s 15 = .nil ∧ Scanned w z back s n := by
  intro start
  have all := (inputs a mem lost bit ready).and w.ordered
  have someRun : ∃ n, ∃ s, (Inward.scan (!back)).Runs start s n t.size := by
    obtain ⟨τ,⟨_,_,_,_,init⟩,e,_⟩ := all.exists
    obtain ⟨s,_,run,_⟩ := Inward.Input.runs init (H:=family w τ)
      (fun k mk => (e.fr.cuts k mk).shrink Set.Subset.rfl e.fr.shrink)
    exact ⟨_,s,run⟩
  obtain ⟨s,go⟩ := Nat.find_spec someRun
  have result : ∀ᶠ τ in levels, (s.heap = t.heap ∧ bankRegs s 0 = .ptr z.addr ∧ bankRegs s 15 = .nil) ∧
      ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
        ∃ u, Found w τ back (firstX back i j) (lastX back i j) u s ∧
          Inward.Budget (oldInner w τ) (oldOuter w τ) (edited w τ) (!back)
            i.point.1 j.point.1 (firstX back i j) u xs.length z.inner.length ∧
          Nat.find someRun ≤ Inward.charge (!back) *
            Inward.count (!back) (oldInner w τ) (edited w τ) (firstX back i j) u := by
    filter_upwards [all,Inward.station_budget w mem] with τ data budget
    obtain ⟨⟨l,j,lo,hi,init⟩,e,_⟩ := data
    obtain ⟨u,x,run,hp,keep,ok⟩ := Inward.Input.runs init (H:=family w τ)
      (fun k mk => (e.fr.cuts k mk).shrink Set.Subset.rfl e.fr.shrink)
    rw [unique_output go run]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,cur,_⟩ := init.lanes
    refine ⟨⟨hp,(keep 0 (by decide)).trans (active_args ..).1,(keep 15 (by decide)).trans cur.2⟩,?_⟩
    intro l' j' lo' hi'
    have p := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis lo lo'
    have q := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis hi hi'
    refine ⟨x,?_,?_,?_⟩
    · rw [firstX,lastX,←p,←q];exact ok
    · rw [firstX,←p,←q];exact budget l j lo hi back x u ok
    rw [firstX,←p,←q]
    exact Nat.find_min' someRun ⟨_,run⟩
  obtain ⟨_,⟨hp,ptr,nil⟩,_⟩ := result.exists
  exact ⟨s,_,go,hp,ptr,nil,result.mono (fun _ h => h.2)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
