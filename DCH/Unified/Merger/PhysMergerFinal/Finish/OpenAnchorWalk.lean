module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Access
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorGuards
import Mathlib.Tactic

/-! Bounded walks in either direction on the representative chain. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace EnclosedSpan.SweepEdges.Anchor

open TwoPhaseEngine DisjointCoreTwoPhase ColumnRay
open Wing SymbolicApply Set Overlay Historical
variable {s : DisjointCoreTwoPhase.State} {h : Heap} {east : Bool} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a b : Point} {x : ℝ} {n : ℕ}
  {loc : Point → Loc} {u : Data} {sd : Bool}

def walk (east : Bool) : ℕ → Machine
  | 0 => .skip _ _
  | n+1 => .seq (port 27) (Ribbon.sampleArc east) (branch east (walk east n))

theorem walk_runs (path : Ribbon.Road east T H τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    (cur : At s w (loc a)) (m : a ∈ ClippedChain T H) (lt : Before east a (w.eval τ).1)
    (bound : Budget east T H a (w.eval τ).1 n) :
    ∃ t, (walk east n).Runs s t (Ribbon.unitCost*n) s.size ∧ Keep s t ∧ Found east T H τ loc w t := by
  induction n generalizing a s with
  | zero => exact (Nat.lt_irrefl 0 (bound.pos m lt)).elim
  | succ n ih =>
    obtain ⟨b,mb,arc⟩ := Wing.neighbor m lt dom
    obtain ⟨u,go,keep,next,prev,bit⟩ := Ribbon.sampleArc_runs path sub cur ready arc mb (signs b mb)
    have tail : ∃ t, (if Before east b (w.eval τ).1 then walk east n else
        Routine.skip R_tp 10).Runs u t (Ribbon.unitCost*n) u.size ∧ Keep u t ∧ Found east T H τ loc w t := by
      split
      · exact ih (by rw [keep.1];exact sub) next mb (by assumption) (bound.step arc lt)
      exact ⟨u,(Routine.skip_runs _).mono (Nat.zero_le _) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,
        Ribbon.located path arc lt (by assumption) next prev⟩
    obtain ⟨t,run,kt,out⟩ := tail
    have call := Routine.seq_runs (port 27) go (branch_runs bit run)
    rw [walk]
    exact ⟨_,call.mono (by rw [Nat.mul_succ];unfold Ribbon.unitCost;omega) (max_le le_rfl go.output_size),
      ⟨kt.1.trans keep.1,fun j l r => (kt.2 j l r).trans (keep.2 j l r)⟩,out⟩


theorem bound (surf : Ribbon.Surface u sd h τ T H) {l r : ℝ}
    (width : DCH.Merger.closedColumns (UpperChain (discretize T H)) l r ≤ 16)
    (scope : ∀ p ∈ upperVertices T, p.1 ∈ Wing.zone east a x → p = a ∨ p.1 ∈ Icc l r) :
    Budget east (Ribbon.reps u sd τ) ∅ a x 37 := by
  let R := Ribbon.reps u sd τ
  let L := UpperChain (discretize R ∅)
  let work := L.filter fun z => decide (z.1 ∈ Icc l r)
  have vol := surf.volume l r
  have le : DCH.Merger.closedColumns L l r ≤ 36 := by
    have openLe := Historical.open_le_closed (UpperChain (discretize T H)) l r
    have more := closed_open_columns L (upperChain_increasing _) l r
    unfold L R at more ⊢
    omega
  rw [DCH.Merger.closedColumns,List.countP_eq_length_filter] at le
  have card : (insert a work.toFinset).card ≤ 37 := by
    have one : work.toFinset.card ≤ 36 := work.toFinset_card_le.trans le
    exact (Finset.card_insert_le a _).trans (by omega)
  intro ys ord pts
  have nd : ys.Nodup := ord.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  rw [←List.toFinset_card_of_nodup nd]
  refine (Finset.card_le_card ?_).trans card
  intro p mp
  obtain ⟨m,between⟩ := pts p (List.mem_toFinset.mp mp)
  have upper : p ∈ upperVertices T := by
    rw [surf.chain] at m
    obtain ⟨v,mv,_,rfl⟩ := Ribbon.mem_reps.mp m
    exact surf.vertex mv
  rcases scope p upper between with eq|inside
  · exact Finset.mem_insert.mpr (.inl eq)
  refine Finset.mem_insert.mpr (.inr (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨mem_upperChain.mpr ?_,decide_eq_true inside⟩)))
  simpa only [R,upperVertices,ClippedChain,discretize_exact] using m

theorem locate (surf : Ribbon.Surface u sd h τ T H)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ u.lane sd, Exact.XSign true (Exact.point w) τ z)
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    {v : Loc} (cur : At s w v) (m : v ∈ u.lane sd)
    (open_ : Ribbon.Exposed (u.lane sd) v)
    (lt : Before east (v.eval τ) (w.eval τ).1)
    (limit : Budget east (Ribbon.reps u sd τ) ∅ (v.eval τ) (w.eval τ).1 n) :
    ∃ t, ∃ win : ColumnRay.Window, (walk east n).Runs s t (Ribbon.unitCost*n) s.size ∧ Keep s t ∧
      Ribbon.Gap u sd win.l win.r ∧ Exact.Bracket τ win (w.eval τ) ∧
      bankRegs t (if east then 13 else 12) = .ptr win.l.cache ∧
      bankRegs t (if east then 12 else 13) = .ptr win.r.cache := by
  obtain ⟨loc,inv,mem,road⟩ := surf.road v
  obtain ⟨t,run,keep,l,r,adj,hit,pl,pr⟩ := walk_runs (road east) ready
    (fun _ h => signs _ (mem _ h)) (surf.inner dom) sub
      (by rw [inv v m];exact cur) ((surf.in_reps m).mpr open_) lt limit
  have step := surf.arrow (mem _ adj.1) (mem _ adj.2.1) (by
    rw [(road east).eval _ adj.1,(road east).eval _ adj.2.1]
    exact adj)
  exact ⟨_,_,run,keep,surf.gap_of_arrow step.1,hit,pl,pr⟩

end EnclosedSpan.SweepEdges.Anchor
end DCH.Unified.Merger.PhysMergerFinal.Finish
