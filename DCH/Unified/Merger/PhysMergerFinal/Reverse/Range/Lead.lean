module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Path
import Mathlib.Tactic

/-! Route the raw equality cursor back to the immediately preceding visible locator. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

open Wing DisjointCoreCreate.Bridge
variable {l a b : Loc}

def West (x : Data) (sd : Bool) (τ : Params) (a : Loc) (atX : ℝ) : Prop :=
  a ∈ x.lane sd ∧ (a.eval τ).1 ≤ atX ∧
    ∀ v ∈ x.lane sd, (a.eval τ).1 < (v.eval τ).1 → atX < (v.eval τ).1

def Lead (h : Heap) (i : ℕ) (p : Word) : Prop :=
  ∃ row, h.lookup i = some row ∧ (row 7 = .nil ∧ row 2 = p ∨
    ∃ k r, row 7 = .ptr k ∧ h.lookup k = some r ∧ r 8 = p)

theorem Lead.on (lead : Lead f i ptr) (safe : Index.Safe f g) (sub : Seed.Contains g h) :
    Lead h i ptr := by
  obtain ⟨row,rd,west⟩ := lead
  obtain ⟨_,lk,eq,_⟩ := safe.read rd
  refine ⟨_,sub _ _ lk,?_⟩
  rcases west with ⟨no,cache⟩|⟨k,r,pos,cut,tip⟩
  · exact .inl ⟨(eq _ (by decide) (by decide)).trans no,
      (eq _ (by decide) (by decide)).trans cache⟩
  obtain ⟨_,hit,keep,_⟩ := safe.read cut
  exact .inr ⟨k,_,(eq _ (by decide) (by decide)).trans pos,sub _ _ hit,
    (keep _ (by decide) (by decide)).trans tip⟩

theorem West.lead (start : West x sd τ a low) (surf : ClippedSurface x sd f τ T H)
    (off : ¬SpineFront.Sheltered (x.lane sd) a)
    (inv : ∀ p ∈ x.lane sd, loc (p.eval τ) = p) :
    ∃ z, Index.Tight (visible T H) ∅ z low ∧ Lead f a.addr (.ptr (loc z).cache) := by
  obtain ⟨ma,le,first⟩ := start
  obtain ⟨_,_,eq⟩ := List.append_of_mem ma
  obtain ⟨_,rd,_,ca,_,mark⟩ := surf.lane.pin.links _ _ _ eq
  have mark := mark.resolve_right (fun m => off m.2)
  have expand {z : Point} (m : z ∈ UpperChain (discretize (visible T H) ∅)) :
      ∃ v ∈ x.lane sd, v.eval τ = z ∧ v.shortcut = none := by
    obtain ⟨mv,hit⟩ := visible_list.mp m
    obtain ⟨v,n,rfl⟩ := locate surf mv
    exact ⟨v,n,rfl,(surf.clear_iff n).mp hit⟩
  by_cases h : a.shortcut = none
  · rw [h] at mark
    refine ⟨a.eval τ,⟨(clear surf ma).mpr h,le,?_⟩,_,rd,.inl ⟨mark,by rwa [inv _ ma]⟩⟩
    intro z mz lt
    obtain ⟨_,n,rfl,_⟩ := expand mz
    exact first _ n lt
  obtain ⟨k,mk,hk⟩ := guards surf ma h
  obtain ⟨l,r,br,scope,_,cut,left,_⟩ := surf.guards k mk
  obtain ⟨lt,gt⟩ := (scope _ ma).mp hk
  rw [hk] at mark
  refine ⟨l.eval τ,⟨(clear surf br.left).mpr br.clearLeft,lt.le.trans le,?_⟩,_,rd,
    .inr ⟨_,_,mark,cut,by rwa [inv _ br.left]⟩⟩
  intro z mz before
  obtain ⟨v,n,rfl,cl⟩ := expand mz
  apply first _ n
  apply gt.trans_le
  by_contra! smaller
  have := (scope _ n).mpr ⟨before,smaller⟩
  rw [cl] at this;contradiction

open Set
private theorem same_side {u v z : Point} {sc : Shortcut}
    (left : sc.height u.1 < u.2) (right : sc.height v.1 < v.2)
    (hit : z ∈ segment ℝ u v) : sc.height z.1 < z.2 := by
  obtain ⟨α,β,hα,hβ,sum,eq⟩ := hit
  rw [←eq]
  change sc.height (α*u.1+β*v.1) < α*u.2+β*v.2
  rw [show sc.height (α*u.1+β*v.1) = α*sc.height u.1 + β*sc.height v.1 by
    rw [show α = 1 - β by linarith]
    unfold Shortcut.height
    ring]
  rcases hα.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left left.le hα)
      (mul_lt_mul_of_pos_left right (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left left h)
    (mul_le_mul_of_nonneg_left right.le hβ)

/-- The support edge of a crossing cannot have both endpoints above a
single shortcut. The marker at its western endpoint is therefore readable. -/
theorem equality_open {e : EdgeEquality S T H} {v : Point}
    (surf : ClippedSurface x sd f τ T H) (ma : a ∈ x.lane sd)
    (edge : Adjacent (upperVertices T) (a.eval τ) v)
    (hit : e.point ∈ segment ℝ (a.eval τ) v) :
    ¬SpineFront.Sheltered (x.lane sd) a := by
  rintro ⟨pre,p,q,tail,eq,_,covered,_,_,same⟩
  have pair : Consecutive (x.lane sd) a q := ⟨pre ++ [p],tail,by simpa using eq⟩
  have adj := pair.eval surf.lane.chain.order
  have next : q.eval τ = v := upperVertex_x_injective adj.2.1 edge.2.1
    (le_antisymm (adj.2.2.2 _ edge.2.1 edge.2.2.1) (edge.2.2.2 _ adj.2.1 adj.2.2.1))
  obtain ⟨k,mk,own⟩ := guards surf ma covered
  obtain ⟨sc,ev,lt⟩ := (surf.owners _ ma _ mk).mp own
  obtain ⟨sc',ev',gt⟩ := (surf.owners _ pair.mem.2 _ mk).mp (same.trans own)
  obtain rfl := Option.some.inj (ev'.symm.trans ev)
  change sc'.height (q.eval τ).1 < (q.eval τ).2 at gt
  rw [next] at gt
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have mem : e.point ∈ clippedRegion (upperClosure T) H := closed.closure_eq ▸ e.facing.1
  rw [←surf.region] at mem
  exact (same_side lt gt hit).not_ge ((mem_clippedRegion.mp mem).2 _
    (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mk,ev⟩)))

/-- The support edge of a crossing cannot have both endpoints above a
single shortcut. The marker at its eastern endpoint is therefore readable. -/
theorem equality_eastern {e : EdgeEquality S T H} {v : Point}
    (order : (x.lane sd).map (Loc.eval τ) = UpperChain T)
    (owners : CutList.CurrentOwners τ x sd)
    (region : clippedRegion (upperClosure T) (x.family τ sd) = clippedRegion (upperClosure T) H)
    (marked : a.shortcut ≠ none → ∃ k ∈ x.cuts sd, a.shortcut = some k.addr)
    (ma : a ∈ x.lane sd)
    (edge : Adjacent (upperVertices T) v (a.eval τ))
    (hit : e.point ∈ segment ℝ v (a.eval τ)) :
    ¬SpineFront.Sheltered (x.lane sd) a := by
  rintro ⟨pre,p,q,tail,eq,_,covered,_,same,_⟩
  have pair : Consecutive (x.lane sd) p a := ⟨pre,q::tail,eq⟩
  have adj := pair.eval order
  have next : p.eval τ = v := upperVertex_x_injective adj.1 edge.1 (by
    rcases lt_trichotomy (p.eval τ).1 v.1 with lt|eq|gt
    · exact (edge.2.2.1.not_ge (adj.2.2.2 _ edge.1 lt)).elim
    · exact eq
    exact (adj.2.2.1.not_ge (edge.2.2.2 _ adj.1 gt)).elim)
  obtain ⟨k,mk,own⟩ := marked covered
  obtain ⟨sc,ev,lt⟩ := (owners _ ma _ mk).mp own
  obtain ⟨sc',ev',gt⟩ := (owners _ pair.mem.1 _ mk).mp (same.trans own)
  obtain rfl := Option.some.inj (ev'.symm.trans ev)
  change sc'.height (p.eval τ).1 < (p.eval τ).2 at gt
  rw [next] at gt
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have mem : e.point ∈ clippedRegion (upperClosure T) H := closed.closure_eq ▸ e.facing.1
  rw [←region] at mem
  exact (same_side gt lt hit).not_ge ((mem_clippedRegion.mp mem).2 _
    (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mk,ev⟩)))

theorem equality_open_east {e : EdgeEquality S T H} {v : Point}
    (surf : ClippedSurface x sd f τ T H) (ma : a ∈ x.lane sd)
    (edge : Adjacent (upperVertices T) v (a.eval τ))
    (hit : e.point ∈ segment ℝ v (a.eval τ)) :
    ¬SpineFront.Sheltered (x.lane sd) a :=
  equality_eastern (e:=e) surf.lane.chain.order surf.owners surf.region (guards surf ma) ma edge hit

/-- Both locator addresses stored in a crossing line have ordinary markers. -/
theorem equality_read {e : EdgeEquality S T H}
    (surf : ClippedSurface x sd f τ T H) (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd)
    (edge : Adjacent (upperVertices T) (a.eval τ) (b.eval τ))
    (hit : e.point ∈ segment ℝ (a.eval τ) (b.eval τ)) :
    ¬scalarTag f a.addr ∧ ¬scalarTag f b.addr := by
  have readable (v : Loc) (mem : v ∈ x.lane sd) (safe : ¬SpineFront.Sheltered (x.lane sd) v) :
      ¬scalarTag f v.addr := by
    obtain ⟨_,_,eq⟩ := List.append_of_mem mem
    obtain ⟨_,rd,_,_,_,mark⟩ := surf.lane.pin.links _ _ _ eq
    rintro ⟨_,lk,deep⟩
    cases Option.some.inj (lk.symm.trans rd)
    rw [mark.resolve_right (fun m => safe m.2)] at deep
    cases sh : v.shortcut <;> simp [sh,optPtr] at deep
  exact ⟨readable _ ma (equality_open (e:=e) surf ma edge hit),
    readable _ mb (equality_open_east (e:=e) surf mb edge hit)⟩

theorem strictly_inside {e : EdgeEquality S T H} {u v : Point}
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices T) u v) (hit : e.point ∈ segment ℝ u v) :
    e.point.1 ∈ Ioo u.1 v.1 := by
  have col := Exterior.segment_column edge.2.2.1.le hit
  have on : e.point.2 = roof (UpperChain T) e.point.1 := by
    rw [edge_roof edge col]
    obtain ⟨a,b,_,_,sum,eq⟩ := hit
    rw [←eq]
    change a*u.2+b*v.2 = edgeHeight u v (a*u.1+b*v.1)
    rw [show a = 1-b by linarith]
    simp only [edgeHeight,edgeSlope]
    field_simp [sub_ne_zero.mpr edge.2.2.1.ne']
    ring
  have opp : Contact.Opposite S T T := ⟨gp,dis,upperVertices_subset T⟩
  exact ⟨lt_of_le_of_ne col.1 (opp.miss e on _ edge.1),
    lt_of_le_of_ne col.2 (Ne.symm (opp.miss e on _ edge.2.1))⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
