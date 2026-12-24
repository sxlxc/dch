module

public import DCH.Unified.Merger.CertRefine.Agreement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.PerturbBridge
open DCH.Merger PerturbCmp Filter
open SymbolicBridgeSearch (SymSearchChain SymSep symBridgeLoop)
open scoped Classical

/-- An unchanged source edge needs only the opposite-side test. For a
search on separated subchains the two dual minima discharge every point
of the search domain. Other points are checked by the surrounding arcs. -/
inductive Edge (I : Inputs) (a b : Point) : Prop
  | source (side : Bool) (onChain : Adjacent (upperVertices (I.side side).toFinset) a b)
      (other : ∀ q ∈ I.side (!side), q.2 ≤ edgeHeight a b q.1)
  | bridge (U V : Finset Point) (contact : BridgeContacts U V a b (edgeSlope a b))
      (outside : ∀ q ∈ I.points, q ∉ U → q ∉ V → q.2 ≤ edgeHeight a b q.1)

theorem Edge.support {I : Inputs} {a b : Point} (edge : Edge I a b) :
    ∀ q ∈ I.points, q.2 ≤ edgeHeight a b q.1 := by
  intro q m
  cases edge with
  | source side adj opp =>
    have mem : q ∈ (I.side side).toFinset ∨ q ∈ I.side (!side) := by
      cases side <;> simp [Inputs.side,Inputs.points] at m ⊢ <;> tauto
    exact mem.elim (fun z => upperEdge_support adj q (subset_upperClosure _ z)) (opp q)
  | bridge U V contact rest =>
    by_cases l : q ∈ U
    · exact (le_edgeHeight_iff ..).mpr (contact.left q l)
    by_cases r : q ∈ V
    · exact (le_edgeHeight_iff ..).mpr (contact.meet.le.trans (contact.right q r))
    exact rest q m l r

theorem Searches.edge {A B : SymSearchChain} {z : SymSep} {t : Params}
    (agree : Searches A B z t) {U V : Finset Point} (a : SearchChain U) (b : SearchChain V)
    (ma : A.MatchesAt t a) (mb : B.MatchesAt t b)
    (left : ∀ x ∈ U, x.1 < z.evalX t) (right : ∀ x ∈ V, z.evalX t < x.1)
    (den : z.denomNeZero t) (jump : Bypasses) {i j : ℕ} {s : ℝ}
    (goal : BridgeContacts U V (a.node i).point (b.node j).point s)
    (fuel : ℕ) (st : SearchPosition) (valid : st.Valid A.length B.length i j)
    (budget : st.size < fuel)
    {r : SearchResult} (hit : symBridgeLoop A B z jump fuel st = some r)
    (I : Inputs)
    (rest : ∀ q ∈ I.points, q ∉ U → q ∉ V →
      q.2 ≤ edgeHeight (a.node r.final.left.atIndex).point (b.node r.final.right.atIndex).point q.1) :
    Edge I (a.node r.final.left.atIndex).point (b.node r.final.right.atIndex).point := by
  have ok : st.Valid a.length b.length i j := by rw [ma.length_eq,mb.length_eq];exact valid
  obtain ⟨y,run,proof⟩ := bridgeLoop_correct a b left right jump goal fuel st ok budget
  rw [agree a b ma mb left right den jump goal fuel st valid,run] at hit
  obtain rfl := Option.some.inj hit
  exact .bridge U V proof.contact rest

structure Boundary (I : Inputs) (xs : List Point) : Prop where
  sorted : xs.Pairwise (fun x y => x.1 < y.1)
  input : xs.toFinset ⊆ I.points
  span : ∀ q ∈ I.points, (∃ l ∈ xs.toFinset, l.1 ≤ q.1) ∧ (∃ r ∈ xs.toFinset, q.1 ≤ r.1)
  edges : ∀ l r, Adjacent xs.toFinset l r → Edge I l r
  turn : ∀ l p r, Adjacent xs.toFinset l p → Adjacent xs.toFinset p r →
    edgeSlope p r < edgeSlope l p

theorem Boundary.visible {I : Inputs} {xs : List Point} (cert : Boundary I xs)
    (gp : GeneralPosition I.points) : xs = I.visible := by
  have top : ∀ p ∈ xs.toFinset, ∀ q ∈ I.points, q.1 = p.1 → q.2 ≤ p.2 := by
    intro p hp q hq eq
    exact (congrArg Prod.snd (gp.columns hq (cert.input hp) eq)).le
  have hull := (upperChain_spec (S:=I.points) (C:=xs.toFinset)
    ⟨cert.input,cert.span,top,fun l r h => (cert.edges l r h).support,cert.turn⟩).1
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim)
    cert.sorted (upperChain_increasing I.points)
  have unique : xs.Nodup := cert.sorted.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  apply (List.perm_ext_iff_of_nodup unique (Tie.Book.nodup I)).mpr
  intro p
  rw [Inputs.visible,mem_upperChain,← hull,Finset.mem_coe,List.mem_toFinset]

theorem of_edges {U : Finset Point} {I : Inputs} {xs : List TaggedPoint}
    (legal : I.Legal) (sub : I.points ⊆ U) (inside : ∀ x ∈ xs, x ∈ activePool U)
    (edges : ∀ᶠ t in levels, Boundary (evaluated t I) (xs.map (TaggedPoint.eval t))) :
    Certificate U I xs := by
  refine ⟨inside,?_⟩
  filter_upwards [supported U,edges] with t ht b
  obtain ⟨hs,C,hc⟩ := ht
  apply b.visible
  rw [paint t I C hc]
  exact C.gp (Tie.confined _ sub) (hs.legal sub legal) _

/-- Apply can retire cuts without changing the clipped region. Creation
contributes its evaluated cut family. Their common boundary is exactly
the intersection on the two original input roofs. -/
theorem shortcut_contacts {t : Params} {A B : Finset Point} {old kept : Finset Shortcut}
    {G : List SymbolicCreate.SymCutGuard} {M V : List TaggedPoint} {D : List SymbolicCreate.SymGap}
    {fresh : Finset Shortcut}
    (applied : clippedRegion (upperClosure A) kept = clippedRegion (upperClosure A) old)
    (prior : ∀ k ∈ old, k.Local (upperClosure B) (upperClosure A))
    (created : SymbolicCreate.symCreateFamily t (SymbolicCreate.symCreate G M V D) = fresh)
    (safe : ∀ k ∈ fresh, k.effective B ∧ k.Local (upperClosure A) (upperClosure B)) :
    frontier (clippedRegion (upperClosure A) kept) ∩
      frontier (clippedRegion (upperClosure B)
        (SymbolicCreate.symCreateFamily t (SymbolicCreate.symCreate G M V D))) =
      upperHull A ∩ upperHull B := by
  rw [applied,created]
  exact localClipPreservesGeometry prior (fun k m => (safe k m).2)

end DCH.Unified.Merger.CertRefine.PerturbBridge
