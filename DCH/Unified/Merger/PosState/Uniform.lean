module

public import DCH.Unified.Merger.PosState.Sound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState.SearchProof
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical
open PointerBridgeSearch
open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

theorem linked_ptrBridgeSearchRoutine_sound_uniform
    (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store PtrRegs 10)
    (hA : Readable s.heap addrA A (jump false))
    (hB : Readable s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    (fuel : ℕ) (st : SearchPosition) (hbudget : st.size < fuel)
    (hU : s.reg rU = .ptr (addrA st.left.atIndex))
    (hV : s.reg rV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg rZ = .ptr addrZ)
    (hULo : s.reg rULo = (PtrWindow.ofWindow addrA A.length st.left).loPtr)
    (hUHi : s.reg rUHi = (PtrWindow.ofWindow addrA A.length st.left).hiPtr)
    (hVLo : s.reg rVLo = (PtrWindow.ofWindow addrB B.length st.right).loPtr)
    (hVHi : s.reg rVHi = (PtrWindow.ofWindow addrB B.length st.right).hiPtr)
    (hvalid_ev : ∀ᶠ t in PerturbCmp.levels,
      ∃ (U V : Finset Point) (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval ∧ B.MatchesAt t B_eval ∧
        (∀ x ∈ U, x.1 < z.evalX t) ∧ (∀ x ∈ V, z.evalX t < x.1) ∧
        z.denomNeZero t ∧
        ∃ (gi gj : ℕ) (s_t : ℝ),
          BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t ∧
          st.Valid A.length B.length gi gj) :
    ∃ (r : SearchResult) (t_store : Store PtrRegs 10),
      symBridgeLoop A B z jump fuel st = some r ∧
      ptrBridgeSearchRoutine.Runs s t_store (ptrSearchStepClock * r.tests + ptrSearchInitClock) s.size ∧
      t_store.heap = s.heap ∧
      t_store.reg rU = .ptr (addrA r.final.left.atIndex) ∧
      t_store.reg rV = .ptr (addrB r.final.right.atIndex) ∧
      t_store.reg rZ = .ptr addrZ ∧
      t_store.reg rOut = .scalar 0 ∧
      ∀ᶠ t in PerturbCmp.levels,
        ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
          A.MatchesAt t A_eval → B.MatchesAt t B_eval →
          (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
          z.denomNeZero t →
          ∀ {gi gj : ℕ} {s_t : ℝ},
            BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t →
            st.Valid A.length B.length gi gj →
            r.Valid A_eval B_eval st ∧
            BridgeContacts U V
              ((A.node r.final.left.atIndex).point.eval t)
              ((B.node r.final.right.atIndex).point.eval t)
              (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
                ((B.node r.final.right.atIndex).point.eval t)) := by
  have hsound := linked_ptrBridgeSearchRoutine_sound U_pool A B z jump hApool hBpool hzpool
    addrA addrB addrZ s hA hB hZ fuel st hbudget hU hV hZptr hULo hUHi hVLo hVHi
  have hcomb : ∀ᶠ t in PerturbCmp.levels,
      ∃ (r : SearchResult) (t_store : Store PtrRegs 10),
        symBridgeLoop A B z jump fuel st = some r ∧
        ptrBridgeSearchRoutine.Runs s t_store (ptrSearchStepClock * r.tests + ptrSearchInitClock) s.size ∧
        t_store.heap = s.heap ∧
        t_store.reg rU = .ptr (addrA r.final.left.atIndex) ∧
        t_store.reg rV = .ptr (addrB r.final.right.atIndex) ∧
        t_store.reg rZ = .ptr addrZ ∧
        t_store.reg rOut = .scalar 0 := by
    filter_upwards [hsound, hvalid_ev] with t hs hv
    obtain ⟨U, V, A_eval, B_eval, hAm, hBm, hL, hR, hzd, gi, gj, s_t, hgoal, hval⟩ := hv
    obtain ⟨r, t_store, hsym, _, _, hrun, hheap, hu, hv', hz', hout⟩ :=
      hs A_eval B_eval hAm hBm hL hR hzd hgoal hval
    exact ⟨r, t_store, hsym, hrun, hheap, hu, hv', hz', hout⟩
  obtain ⟨_, r, t_store, hsym, hrun, hheap, hu, hv', hz', hout⟩ := hcomb.exists
  refine ⟨r, t_store, hsym, hrun, hheap, hu, hv', hz', hout, ?_⟩
  filter_upwards [hsound] with t hs
  intro U V A_eval B_eval hAm hBm hL hR hzd gi gj s_t hgoal hval
  obtain ⟨r', _, hsym', hrvalid', hcontact', _⟩ :=
    hs A_eval B_eval hAm hBm hL hR hzd hgoal hval
  have heq : r = r' := Option.some.inj (hsym.symm.trans hsym')
  subst heq
  exact ⟨hrvalid', hcontact'⟩

end DCH.Unified.Merger.PosState.SearchProof
