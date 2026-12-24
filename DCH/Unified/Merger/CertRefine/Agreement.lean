module

public import DCH.Unified.Merger.CertRefine.Color
public import DCH.Unified.Merger.CertRefine.SymbolicHull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open DCH.Merger PerturbCmp Filter PointerMachine
open scoped Classical

namespace PerturbBridge
open SymbolicBridgeSearch (SymSearchChain SymSep symBridgeLoop)
open SymbolicCreate (SymCutGuard SymGap symCreate)
open SymbolicApply (CandMatchesAt expectedOwnerWord)

/-- All bridge probes on these chains, including intermediate search states. -/
def Searches (A B : SymSearchChain) (z : SymSep) (t : Params) : Prop :=
  ∀ {U V : Finset Point} (a : SearchChain U) (b : SearchChain V),
    A.MatchesAt t a → B.MatchesAt t b →
    (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
    z.denomNeZero t → ∀ (jump : Bypasses) {i j : ℕ} {s : ℝ},
    BridgeContacts U V (a.node i).point (b.node j).point s →
    ∀ (fuel : ℕ) (st : SearchPosition), st.Valid A.length B.length i j →
      symBridgeLoop A B z jump fuel st = bridgeLoop a b (z.evalX t) jump fuel st

def Creates (G : List SymCutGuard) (M V : List TaggedPoint) (D : List SymGap)
    (t : Params) : Prop :=
  ∀ L : List Overlay.CutGuard, (∀ g ∈ G, g.denominatorsNeZero t) →
    (∀ g ∈ D, g.denominatorsNeZero t) → List.Forall₂ (fun g k => g.Matches t k) G L →
    let r := CreateShortcuts.create L (M.map (·.eval t)) (V.map (·.eval t)) (D.map (·.eval t))
    List.Forall₂ (fun g k => g.Matches t k) (symCreate G M V D).1 r.saved ∧
    List.Forall₂ (fun (s : SymbolicCreate.SymShortcut) (k : Shortcut) =>
      k.left = s.left.eval t ∧ k.right = s.right.eval t) (symCreate G M V D).2 r.newCuts

/-- Uniform over all patches and owner caches in the pool. -/
def Applies (U : Finset Point) (t : Params) : Prop :=
  ∀ (addr : Shortcut → ℕ) (v : SpliceView) (a : v.AnchorOwners)
    (x y z : Option (ℕ × SymbolicApply.SymShortcut)) (p : TaggedPoint),
    p ∈ activePool U →
    (∀ c ∈ x.toList ++ y.toList ++ z.toList, c.2.a ∈ activePool U ∧ c.2.b ∈ activePool U) →
    CandMatchesAt t addr x a.left → CandMatchesAt t addr y a.center →
    CandMatchesAt t addr z a.right → expectedOwnerWord x y z p =
      (a.mark (p.eval t)).owner.elim .nil (fun k => .ptr (addr k))

theorem Tests.applies {U t} (h : Tests U t) : Applies U t := by
  intro addr v a x y z p hp pool hx hy hz
  exact SymbolicApply.expectedOwnerWord_agrees_at hx hy hz fun c m =>
    h.turn _ (pool c m).1 _ (pool c m).2 _ hp

/-- A single realization works for both visible chains, the replacement report,
all candidate marks, and the supplied search and guard scans. -/
theorem simultaneous {I : Inputs} {side : Bool} {p : Point} {L : List Point}
    (legal : I.Legal) (edit : LegalReplace I side p L) (U : Finset Point)
    (old : I.points ⊆ U) (new : (I.replace side p L).points ⊆ U)
    (A B : SymSearchChain) (z : SymSep) (ha : A.pointsIn U) (hb : B.pointsIn U)
    (hz : ∀ q ∈ z.points, q ∈ activePool U)
    (G : List SymCutGuard) (M V : List TaggedPoint) (D : List SymGap)
    (hg : ∀ g ∈ G, ∀ q ∈ g.points, q ∈ activePool U)
    (hm : ∀ q ∈ M, q ∈ activePool U) (hv : ∀ q ∈ V, q ∈ activePool U)
    (hd : ∀ g ∈ D, ∀ q ∈ g.points, q ∈ activePool U) :
    let J := I.replace side p L
    ∀ᶠ t in levels, Searches A B z t ∧ Creates G M V D t ∧ Applies U t ∧
      (hull I).map (TaggedPoint.eval t) = (evaluated t I).visible ∧
      (hull J).map (TaggedPoint.eval t) = (evaluated t J).visible ∧
      decode (hull I) = I.visible ∧ decode (hull J) = J.visible ∧
      delta (hull I) (hull J) = I.report J := by
  dsimp only
  filter_upwards [SymbolicBridgeSearch.symBridgeLoop_agrees U A B z ha hb hz,
    SymbolicCreate.symCreate_agrees U G M V D hg hm hv hd,tests U,
    (hull_certificate legal old).2,(hull_certificate edit.result new).2] with t a b h x y
  exact ⟨a,b,h.applies,x,y,hull_visible legal,hull_visible edit.result,hull_report legal edit⟩

end PerturbBridge

open SymbolicApply
open Color (port)

theorem colorOracleRoutine_sound (s : Color.State) {item cache : ℕ} {p : TaggedPoint}
    {red blue : SymShortcut} (cur : s.reg (port 1) = .ptr item)
    (payload : Splitter.Points s.heap (.ptr item) (.ptr cache))
    (pt : TaggedPointRow s.heap cache p) (r : Color.Stored s 4 red) (b : Color.Stored s 5 blue)
    (U : Finset Point) (hp : p ∈ activePool U)
    (hr : red.a ∈ activePool U ∧ red.b ∈ activePool U)
    (hb : blue.a ∈ activePool U ∧ blue.b ∈ activePool U) :
    ∃ u, colorOracleRoutine.Runs s u (2 * Color.clock + 1) s.size ∧ u.heap = s.heap ∧
      (∀ j : Fin 32, j ≠ 2 → j ≠ 3 → u.reg (port j) = s.reg (port j)) ∧
      ∀ᶠ t in levels, ∀ k l : Shortcut, red.MatchesAt t k → blue.MatchesAt t l →
        u.reg (port 2) = Splitter.bitWord (decide (k.height (p.eval t).1 < (p.eval t).2)) ∧
        u.reg (port 3) = Splitter.bitWord (decide (l.height (p.eval t).1 < (p.eval t).2)) := by
  obtain ⟨u,run,heap,a,c,keep⟩ := colorOracleRoutine_runs s cur payload pt r b
  refine ⟨u,run,heap,keep,?_⟩
  filter_upwards [PerturbBridge.tests U] with t h
  intro k l hk hl
  rw [a,c,strictlyAbove_eq_decide_at hk (h.turn _ hr.1 _ hr.2 _ hp),
    strictlyAbove_eq_decide_at hl (h.turn _ hb.1 _ hb.2 _ hp)]
  exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.CertRefine
