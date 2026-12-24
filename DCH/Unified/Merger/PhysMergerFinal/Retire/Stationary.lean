module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Exhausted
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Search
import Mathlib.Tactic

/-! Exhaustion recovers the whole old payload, up to the two boundary columns.
The same phase drop pays for scanning and releasing this worklist cell. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


open Set Contact Inward Historical
open Launch (edited family oldInner oldOuter)

variable {S V T : Finset Point} {H : Finset Shortcut} {lo hi : ℝ}
  {back : Bool} {τ : Params} {rows : List Loc} {n m k : ℕ}

theorem payload_full (back : Bool)
    (shape : rows.map (Loc.eval τ) = closedPart (UpperChain S) lo hi) :
    rows.length ≤ (between (!back) S (if back then hi else lo) (if back then lo else hi)).card + 2 := by
  let A := between (!back) S (if back then hi else lo) (if back then lo else hi)
  let atX (x : ℝ) : Point := (x,roof (UpperChain S) x)
  let L := closedPart (UpperChain S) lo hi
  have nd : L.Nodup :=
    List.Nodup.filter _ ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e))
  have sub : L.toFinset ⊆ insert (atX lo) (insert (atX hi) A) := by
    intro v mem
    obtain ⟨p,q⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
    have inside : v.1 ∈ Icc lo hi := of_decide_eq_true q
    have vertex := mem_upperChain.mp p
    have eq : v = atX v.1 := Prod.ext rfl (RoofSite.vertex_height vertex)
    rcases inside.1.eq_or_lt with west|west
    · exact Finset.mem_insert.mpr (.inl (eq.trans (congrArg atX west.symm)))
    refine Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr ?_))
    rcases inside.2.eq_or_lt with east|east
    · exact .inl (eq.trans (congrArg atX east))
    refine .inr (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr vertex,?_⟩)
    cases back <;> simp [axis,west,east]
  rw [←List.length_map (f:=Loc.eval τ),shape,←List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))

structure Certified (S V T : Finset Point) (H : Finset Shortcut)
    (lo hi : ℝ) (back : Bool) (packet payload n : ℕ) : Prop where
  model : RoofSite S T (discretize T H) H lo hi
  raw : Reversed S T lo hi
  reversed : Reversed S (discretize T H) lo hi
  tiling : SiteBand.Tiling (discretize T H) lo hi [piece S T H lo hi]
  length : ∀ old new csp, payload ≤ intervalWeight S (phaseDrop S V T old new csp) lo hi + 2
  paid : ∀ old new csp, n + rate * (1+payload) ≤
    (Inward.charge (!back)+rate) * (intervalWeight S (phaseDrop S V T old new csp) lo hi + packet + 3)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {s : State}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}

def Lost (w : Work root I J K G u b flip p xs h f src out) (z : SiteData) (back : Bool) (n : ℕ) :=
  ∀ᶠ τ in levels, ∀ i j : Launch.End w τ,
    z.lo.matches τ false i → z.hi.matches τ true j →
    Certified (oldInner w τ) (oldOuter w τ) (edited w τ) (family w τ)
      i.point.1 j.point.1 back xs.length z.inner.length n

theorem lost (mem : z ∈ stream false w.hist) (scan : Launch.Scanned w z back s n)
    (nil : bankRegs s 6 = .nil) : Lost w z back n := by
  filter_upwards [w.ordered,scan] with τ data checked
  obtain ⟨e,_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,lo,_,hi,left,right,shape⟩ := order.stationary_band mem
  intro i j low high
  have a := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis left low
  have d := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis right high
  have model : RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
      (family w τ) i.point.1 j.point.1 :=
    (RoofSite.on_domains e.fr.gp e.fr.dis
      (G:=family w τ) (fun k mk => (e.fr.cuts k mk).shrink Set.Subset.rfl e.fr.shrink)
      e.fr.domain).restrict (lo.trans_eq a) (d.symm.trans_le hi)
  obtain ⟨v,result,budget,bill⟩ := checked i j low high
  obtain ⟨last,rev⟩ := exhaustion (back:=back) (lo:=i.point.1) (hi:=j.point.1) result nil
  have inv := rev.clipped model
  subst v
  rw [a,d] at shape
  have len (old new csp) := (payload_full back shape).trans
    (Nat.add_le_add_right (budget.credit old new csp) 2)
  refine ⟨model,rev,inv,inv.tiles _ _,len,?_⟩
  intro old new csp
  rw [Nat.add_mul]
  refine Nat.add_le_add (bill.trans (Nat.mul_le_mul_left _ ((budget.paid old new csp).trans ?_)))
    (Nat.mul_le_mul_left _ ?_)
  · omega
  have := len old new csp
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
