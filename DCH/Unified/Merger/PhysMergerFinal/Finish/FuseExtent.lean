module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProtected
import Mathlib.Tactic

/-! A hidden point is inside the replacement run exactly when its old
chord belongs to the open slab. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem revealed (mw : w ∈ H)
    (apart : (↑H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T)))
    (small : w.extent (upperClosure T) ⊆ gap.slab)
    {p : Point} (mp : p ∈ upperVertices T) (cover : p.1 ∈ w.extent (upperClosure T)) :
    p ∈ gap.eligible (protectedCuts gap) := by
  refine List.mem_filter.mpr ⟨mem_vertices.mpr ⟨mp,small cover⟩,decide_eq_true ?_⟩
  intro u mu hit
  obtain ⟨old,out⟩ := Finset.mem_filter.mp mu
  have ne : w ≠ u := fun eq => out (eq ▸ small)
  exact Set.disjoint_left.mp (apart mw old ne) cover hit

theorem extent_iff (run : matchesRun gap τ l r vs)
    (lane : xs = span pre l vs r tail)
    (ord : xs.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (mark : ∀ p ∈ xs, p.shortcut = some i ↔ (p.eval τ).1 ∈ Set.Ioo w.left.1 w.right.1)
    (mw : w ∈ H) (ext : w.extent (upperClosure T) = Set.Icc w.left.1 w.right.1)
    (apart : (↑H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T)))
    (mv : v ∈ xs) (hit : v.shortcut = some i) (vert : v.eval τ ∈ upperVertices T) :
    w.extent (upperClosure T) ⊆ gap.slab ↔ v ∈ vs := by
  have middle := (mark v mv).mp hit
  have actual : (v.eval τ).1 ∈ w.extent (upperClosure T) := by
    rw [ext];exact ⟨middle.1.le,middle.2.le⟩
  have ml : l ∈ xs := by simp [lane,span]
  have mr : r ∈ xs := by simp [lane,span]
  have strict := ord
  rw [lane,span,List.pairwise_append,List.pairwise_append] at ord
  constructor
  · intro small
    have yes := revealed mw apart small vert actual
    rw [run] at yes
    have sub : (l :: vs ++ [r]) ⊆ xs := by
      intro a ha;simp [lane,span] at ha ⊢;tauto
    have incl : v.eval τ ∈ (l::vs ++ [r]).map (Loc.eval τ) := by simpa using yes
    obtain ⟨y,my,eq⟩ := List.mem_map.mp incl
    have nd : (xs.map (Loc.eval τ)).Nodup := by
      have order : (xs.map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) :=
        List.pairwise_map.mpr strict
      exact order.imp (fun p => fun e => p.ne (congrArg Prod.fst e))
    have same := List.inj_on_of_nodup_map nd (sub my) mv eq
    subst y
    have nl : v ≠ l := by rintro rfl;cases west.symm.trans hit
    have nr : v ≠ r := by rintro rfl;cases east.symm.trans hit
    simp [nl,nr] at my
    exact my
  intro inside
  have low := ord.1.2.2 l (by simp) v inside
  have high := ord.2.2 v (List.mem_append_right _ inside) r List.mem_cons_self
  have left : (l.eval τ).1 ≤ w.left.1 := by
    by_contra! less
    cases west.symm.trans ((mark l ml).mpr ⟨less,low.trans middle.2⟩)
  have right : w.right.1 ≤ (r.eval τ).1 := by
    by_contra! less
    cases east.symm.trans ((mark r mr).mpr ⟨middle.1.trans high,less⟩)
  rw [ext]
  exact fun _ m => ⟨run.inside.1.trans_le (left.trans m.1), (m.2.trans right).trans_lt run.inside.2⟩

def MarkedAt (x : Data) (d : Bool) (τ : Params) (T : Finset Point) (u : Cut) :=
  ∀ w, u.symbolic.evalOption τ = some w →
    w.extent (upperClosure T) = Set.Icc w.left.1 w.right.1 ∧
    ∀ p ∈ x.lane d, p.shortcut = some u.addr ↔ (p.eval τ).1 ∈ Set.Ioo w.left.1 w.right.1

theorem marked_at (a : State x root h) (geo : Geometry x I) (d : Bool) :
    ∀ᶠ τ in levels, ∀ u ∈ x.cuts d, MarkedAt x d τ ((I τ).side d).toFinset u := by
  refine (eventually_all_finite (x.cuts d).finite_toSet).mpr fun u mu => ?_
  obtain ⟨l,r,br,_⟩ := a.guards d u mu
  filter_upwards [geo.lanes,br.run] with τ info run
  intro w ev
  obtain ⟨lo,hi⟩ : w.left = u.left.eval τ ∧ w.right = u.right.eval τ := by
    unfold SymShortcut.evalOption at ev
    split at ev
    · cases Option.some.inj ev;exact ⟨rfl,rfl⟩
    contradiction
  have left : w.left = l.eval τ :=
    lo.trans (congrArg (TaggedPoint.eval τ) (br.leftTip (geo.chords d u mu).1).symm)
  have right : w.right = r.eval τ :=
    hi.trans (congrArg (TaggedPoint.eval τ) (br.rightTip (geo.chords d u mu).2).symm)
  have vert (v) (m : v ∈ x.lane d) : v.eval τ ∈ upperVertices ((I τ).side d).toFinset := by
    rw [←mem_upperChain,←info.1.side_canonical,←info.2];exact List.mem_map_of_mem m
  rw [left,right]
  exact ⟨w.extent_of_vertices (left.symm ▸ vert _ br.left) (right.symm ▸ vert _ br.right)
    |>.trans (by rw [left,right]),run.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
