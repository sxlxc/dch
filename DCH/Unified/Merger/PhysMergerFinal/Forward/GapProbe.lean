module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.TestEdge
import Mathlib.Tactic

/-! Test just the two boundary edges of a gap. The interior case uses
the shortcut locality theorem and performs no raw traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Loc} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

structure Gap (x : Data) (sd : Bool) (h : Heap) (S T : Finset Point) (H : Finset Shortcut)
    (τ : Params) (loc : Point → Loc) (w a b : Loc) : Prop where
  surf : Ribbon.Surface x sd h τ T H
  access : Ribbon.Locator x sd τ loc
  path : ∀ dir, Wing.RawPath dir T τ h loc
  cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)
  vertex : w.eval τ ∈ upperVertices S
  dom : InnerSpan (UpperChain T) (w.eval τ).1
  edge : Ribbon.Gap x sd a b
  leftOf : (a.eval τ).1 ≤ (w.eval τ).1
  rightOf : (w.eval τ).1 < (b.eval τ).1
  cached : TaggedPointRow h w.cache w.point
  xs : ∀ x ∈ ClippedChain T ∅, Exact.XSign true (Exact.point w) τ (loc x)
  sign : ∀ u v, Adjacent (ClippedChain T ∅) u v →
      Exact.SideSign true (Exact.point w) τ (loc u) (loc v)

structure Held (h : Heap) (w a b : Loc) (s : State) : Prop where
  sub : Seed.Contains h s.heap
  args : (Exact.point w).loaded s
  nil : bankRegs s 15 = .nil
  left : bankRegs s 18 = .ptr a.cache
  right : bankRegs s 19 = .ptr b.cache

theorem Held.keep (held : Held h w a b s) (k : Wing.Keep s t) : Held h w a b t := by
  obtain ⟨sub,⟨x1,x2,x3,x4⟩,nil,l,r⟩ := held
  refine ⟨by rw [k.1];exact sub,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals rwa [k.2 _ (by decide) (by decide)]

def loadGuard (east : Bool) : Step R_tp 10 :=
  .copy (high (if east then 18 else 19)) (high 12)

def approach (east : Bool) : Machine :=
  .seq (port 27) ((loadGuard east).toRoutine (port 27)) (Wing.rawProbe east)

def approachFee := 13 + Zone.cost false true

theorem Gap.approach_runs (gap : Gap x sd h S T H τ loc w a b) (cur : Held h w a b s)
    (east : Bool) :
    let p := (if east then a else b).eval τ
    ∃ t q, (approach east).Runs s t approachFee s.size ∧ Wing.Keep s t ∧
      Wing.Arc east T ∅ p q ∧
      (t.reg (port 14) = t.reg (high 15) ↔ (w.eval τ).1 < q.1) ∧
      (¬ Wing.Before east q (w.eval τ).1 → Wing.Found east T ∅ τ loc w t) := by
  intro p
  have m : (if east then a else b) ∈ x.lane sd := by
    cases east
    · exact gap.edge.right
    exact gap.edge.left
  have mp : p ∈ ClippedChain T ∅ := by
    rw [Contact.raw_chain,←mem_upperChain,←gap.surf.lane.chain.order]
    exact List.mem_map_of_mem m
  have good : Wing.Before east p (w.eval τ).1 := by
    unfold p
    cases east
    · exact gap.rightOf
    exact gap.leftOf
  obtain ⟨q,mq,arc⟩ := Wing.neighbor mp good gap.dom
  let u := s.put (high 12) (.ptr (loc p).cache)
  have get : s.reg (high (if east then 18 else 19)) = .ptr (loc p).cache := by
    rw [show loc p = _ from gap.access.inverse _ m]
    cases east
    · exact cur.right
    exact cur.left
  have prep : ((loadGuard east).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [loadGuard,Step.exec,u,get])).1
  have k : Wing.Keep s u := ⟨rfl,fun _ ne _ => Function.update_of_ne (Exact.high_ne ne) ..⟩
  have start : Wing.At u w (loc p) := ⟨Function.update_self ..,(cur.keep k).nil,(cur.keep k).args⟩
  have cw := gap.cached
  obtain ⟨t,go,kt,out,prev,bit⟩ := Wing.rawProbe_runs (gap.path east) (cur.keep k).sub start
    ⟨cw,cw,cw,cw⟩ arc mq (gap.xs _ mq)
  exact ⟨_,_,(Routine.seq_runs _ prep go).mono (by unfold approachFee;omega)
    (max_le le_rfl prep.output_size),compose k kt,arc,bit,
      fun lt => Wing.rawFound (gap.path east) arc good lt out prev⟩

theorem Gap.test (gap : Gap x sd h S T H τ loc w a b) (cur : Held h w a b s)
    (raw : Wing.Found east T ∅ τ loc w s) :
    ∃ t, (testEdge east).Runs s t edgeFee s.size ∧ Wing.Keep s t ∧ Chosen T H τ loc w a b t :=
  testEdge_runs (gap.path true) gap.cuts gap.vertex gap.dom gap.cached gap.sign cur.sub
    cur.args.2.2.1 cur.nil cur.left cur.right raw

def fromRight : Machine :=
  .seq (port 27) (approach false)
    (ifEq (port 14) (high 15) (putBack.toRoutine (port 27)) (testEdge false))

def inspect : Machine :=
  .seq (port 27) (approach true)
    (ifEq (port 14) (high 15) (testEdge true) fromRight)

def gapFee := approachFee + 2 + (approachFee + 2 + edgeFee)

theorem Gap.right_runs {p : Point} (gap : Gap x sd h S T H τ loc w a b) (cur : Held h w a b s)
    (west : Wing.Arc true T ∅ (a.eval τ) p) (le : p.1 ≤ (w.eval τ).1) :
    ∃ t, fromRight.Runs s t (approachFee + 2 + edgeFee) s.size ∧ Wing.Keep s t ∧
      Chosen T H τ loc w a b t := by
  obtain ⟨u,v,go,k,east,bit,raw⟩ := gap.approach_runs cur false
  by_cases hi : (w.eval τ).1 < v.1
  · have clear : flag T H τ w = false :=
      gap_flag gap.surf gap.cuts gap.vertex gap.edge west east le hi
    have eq := bit.mpr hi
    have bit' : (low u).reg 14 = Shadow.bit (flag T H τ w) := by
      rw [Fusion.reg_low,eq,clear];exact (cur.keep k).nil
    obtain ⟨t,done,kt,out⟩ := putBack_runs (cur.keep k).left (cur.keep k).right bit' clear loc
    refine ⟨_,(Routine.seq_runs _ go (ifEq_true eq done)).mono (by unfold edgeFee;omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),compose k kt,out⟩
  obtain ⟨t,done,kt,out⟩ := gap.test (cur.keep k) (raw hi)
  refine ⟨_,(Routine.seq_runs _ go (ifEq_false (mt bit.mp hi) done)).mono (by omega)
    (max_le le_rfl (max_le go.output_size go.output_size)),compose k kt,out⟩

theorem Gap.inspect_runs (gap : Gap x sd h S T H τ loc w a b) (cur : Held h w a b s) :
    ∃ t, inspect.Runs s t gapFee s.size ∧ Wing.Keep s t ∧ Chosen T H τ loc w a b t := by
  obtain ⟨u,v,go,k,west,bit,raw⟩ := gap.approach_runs cur true
  by_cases lo : (w.eval τ).1 < v.1
  · obtain ⟨t,done,kt,out⟩ := gap.test (cur.keep k) (raw lo.not_ge)
    refine ⟨_,(Routine.seq_runs _ go (ifEq_true (bit.mpr lo) done)).mono (by unfold gapFee;omega)
      (max_le le_rfl (max_le go.output_size go.output_size)),compose k kt,out⟩
  obtain ⟨t,done,kt,out⟩ := gap.right_runs (cur.keep k) west (le_of_not_gt lo)
  refine ⟨_,(Routine.seq_runs _ go (ifEq_false (mt bit.mp lo) done)).mono (by unfold gapFee;omega)
    (max_le le_rfl (max_le go.output_size go.output_size)),compose k kt,out⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
