module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Below
import Mathlib.Tactic

/-! At either boundary of a covered run, orient the raw edge for the
side predicate. An inversion keeps this raw edge for the contact scans.
A selection restores the clear guards from registers 18 and 19. -/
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

def flag (T : Finset Point) (H : Finset Shortcut) (τ : Params) (w : Loc) :=
  decide (Wing.height T H (w.eval τ) ≤ (w.eval τ).2)

def putBack : Step R_tp 10 := .seq (.copy (high 18) (high 13)) (.copy (high 19) (high 12))

def orientEdge (east : Bool) : Step R_tp 10 :=
  if east then .skip else .seqList [
    .copy (high 12) (port 1),.copy (high 13) (high 12),.copy (port 1) (high 13)]

def testEdge (east : Bool) : Machine :=
  .seq (port 27) ((orientEdge east).toRoutine (port 27))
    (.seq (port 27) Wing.aboveAt
      (ifEq (port 14) (high 15) (putBack.toRoutine (port 27)) (.skip _ _)))

def edgeFee := 19 + aboveCode.cost

def Chosen (T : Finset Point) (H : Finset Shortcut) (τ : Params) (loc : Point → Loc)
    (w a b : Loc) (s : State) : Prop :=
  (low s).reg 14 = Shadow.bit (flag T H τ w) ∧
    (flag T H τ w = true → Wing.Found true T ∅ τ loc w s) ∧
    (flag T H τ w = false → bankRegs s 13 = .ptr a.cache ∧ bankRegs s 12 = .ptr b.cache)

theorem compose {u : State} (one : Wing.Keep s t) (two : Wing.Keep t u) : Wing.Keep s u :=
  ⟨two.1.trans one.1,fun j l r => (two.2 j l r).trans (one.2 j l r)⟩

theorem putBack_runs (l : bankRegs s 18 = .ptr a.cache) (r : bankRegs s 19 = .ptr b.cache)
    (bit : (low s).reg 14 = Shadow.bit (flag T H τ w)) (clear : flag T H τ w = false)
    (loc : Point → Loc) :
    ∃ t, (putBack.toRoutine (port 27)).Runs s t 3 s.size ∧ Wing.Keep s t ∧
      Chosen T H τ loc w a b t := by
  let t := (s.put (high 13) (.ptr a.cache)).put (high 12) (.ptr b.cache)
  change s.reg (high 18) = _ at l
  change s.reg (high 19) = _ at r
  have ex : putBack.exec s = some t := by
    simp (disch := apply Exact.high_ne;decide) [putBack,Step.exec,Store.put,l,r,t]
  refine ⟨_,(Step.sound _ _ ex).1,⟨rfl,?_⟩,?_,by simp [clear],?_⟩
  · intro j u v
    change t.reg (high j) = s.reg (high j)
    simp [t,Store.put,Exact.high_ne u,Exact.high_ne v]
  · simpa [Fusion.reg_low,t,Store.put,high,Fusion.separate] using bit
  intro _
  simp (disch := apply Fusion.slots_ne;decide) [bankRegs,Fusion.reg_saved,t,Store.put,high]

theorem orientEdge_runs (found : Wing.Found east T ∅ τ loc w s) :
    ∃ t, ((orientEdge east).toRoutine (port 27)).Runs s t 5 s.size ∧ Wing.Keep s t ∧
      Wing.Found true T ∅ τ loc w t := by
  cases east
  · let t := ((s.put (port 1) (bankRegs s 12)).put (high 12) (bankRegs s 13)).put (high 13) (bankRegs s 12)
    have ex : (orientEdge false).exec s = some t := by
      simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _ | exact Fusion.separate _ _)
        [orientEdge,Step.exec,Step.seqList,t,Store.put,bankRegs,Fusion.reg_saved,high]
    obtain ⟨u,v,adj,br,l,r⟩ := found
    refine ⟨_,(Step.sound _ _ ex).1,⟨rfl,?_⟩,u,v,adj,br,?_⟩
    · intro j lo hi
      change t.reg (high j) = s.reg (high j)
      simp [t,Store.put,Exact.high_ne lo,Exact.high_ne hi,show high j ≠ port 1 from apart _ _]
    simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [t,Store.put,bankRegs,Fusion.reg_saved,high] at l r ⊢
    exact ⟨l,r⟩
  exact ⟨s,((Step.sound _ _ (by rfl : (orientEdge true).exec s = some s)).1).mono
    (by decide) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,found⟩

theorem testEdge_runs (path : Wing.RawPath true T τ h loc)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (vertex : w.eval τ ∈ upperVertices S) (dom : InnerSpan (UpperChain T) (w.eval τ).1)
    (cw : TaggedPointRow h w.cache w.point)
    (sign : ∀ u v, Adjacent (ClippedChain T ∅) u v →
      Exact.SideSign true (Exact.point w) τ (loc u) (loc v))
    (sub : Seed.Contains h s.heap) (ptr : bankRegs s 8 = .ptr w.cache)
    (nil : bankRegs s 15 = .nil)
    (l : bankRegs s 18 = .ptr a.cache) (r : bankRegs s 19 = .ptr b.cache)
    (raw : Wing.Found east T ∅ τ loc w s) :
    ∃ t, (testEdge east).Runs s t edgeFee s.size ∧ Wing.Keep s t ∧ Chosen T H τ loc w a b t := by
  obtain ⟨u,go,keep,found⟩ := orientEdge_runs raw
  obtain ⟨v,test,hp,bank,bit⟩ := found.raw_test path
    ((keep.2 _ (by decide) (by decide)).trans ptr) cw (by rw [keep.1];exact sub) sign
  rw [Contact.raw_flag cuts vertex dom] at bit
  have kv : Wing.Keep s v := compose keep ⟨hp,fun j _ _ => congrFun bank j⟩
  have zero : v.reg (high 15) = .nil := (kv.2 _ (by decide) (by decide)).trans nil
  have out : v.reg (port 14) = Shadow.bit (flag T H τ w) := bit
  cases e : flag T H τ w with
  | false =>
    obtain ⟨z,done,k,choice⟩ := putBack_runs ((kv.2 _ (by decide) (by decide)).trans l)
      ((kv.2 _ (by decide) (by decide)).trans r) bit e loc
    have eq : v.reg (port 14) = v.reg (high 15) := by rw [out,e,zero];rfl
    refine ⟨_,(Routine.seq_runs _ go (Routine.seq_runs _ test (ifEq_true eq done))).mono
      (by unfold edgeFee;omega) ?_,compose kv k,choice⟩
    have := go.output_size
    have := test.output_size
    omega
  | true =>
    have ne : v.reg (port 14) ≠ v.reg (high 15) := by rw [out,e,zero];decide
    refine ⟨_,(Routine.seq_runs _ go (Routine.seq_runs _ test (ifEq_false ne (Routine.skip_runs _)))).mono
      (by unfold edgeFee;omega) ?_,kv,bit,?_,by simp [e]⟩
    · have := go.output_size
      have := test.output_size
      omega
    intro _
    unfold Wing.Found
    rw [bank]
    exact found

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
