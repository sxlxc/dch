module

public import DCH.Unified.Merger.PointerBridgeSearch.Runs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

theorem ptrBridgeSearchRoutine_sound_at {t : Params} {U V : Finset Point}
    (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (A_eval : SearchChain U) (B_eval : SearchChain V)
    (hA_match : A.MatchesAt t A_eval) (hB_match : B.MatchesAt t B_eval)
    (left : ∀ x ∈ U, x.1 < z.evalX t) (right : ∀ x ∈ V, z.evalX t < x.1)
    (oa : OrderedX A) (ob : OrderedX B)
    (hdir : ∀ i < A.length, ∀ j < B.length,
      directionSym (A.node i) (B.node j) z =
        DCH.Merger.direction ((A.node i).eval t) ((B.node j).eval t) (z.evalX t))
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store PtrRegs 10)
    (hA : PtrChainStored s.heap addrA A (jump false))
    (hB : PtrChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    {gi gj : ℕ} {s_t : ℝ}
    (hgoal : BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t)
    (fuel : ℕ) (st : SearchPosition)
    (hval : st.Valid A.length B.length gi gj) (hbudget : st.size < fuel)
    (hU : s.reg rU = .ptr (addrA st.left.atIndex))
    (hV : s.reg rV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg rZ = .ptr addrZ)
    (hULo : s.reg rULo = (PtrWindow.ofWindow addrA A.length st.left).loPtr)
    (hUHi : s.reg rUHi = (PtrWindow.ofWindow addrA A.length st.left).hiPtr)
    (hVLo : s.reg rVLo = (PtrWindow.ofWindow addrB B.length st.right).loPtr)
    (hVHi : s.reg rVHi = (PtrWindow.ofWindow addrB B.length st.right).hiPtr) :
    ∃ (r : SearchResult) (t_store : Store PtrRegs 10),
      symBridgeLoop A B z jump fuel st = some r ∧
      r.Valid A_eval B_eval st ∧
      BridgeContacts U V
        ((A.node r.final.left.atIndex).point.eval t)
        ((B.node r.final.right.atIndex).point.eval t)
        (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
          ((B.node r.final.right.atIndex).point.eval t)) ∧
      ptrBridgeSearchRoutine.Runs s t_store (ptrSearchStepClock * r.tests + ptrSearchInitClock) s.size ∧
      t_store.heap = s.heap ∧
      t_store.reg rU = .ptr (addrA r.final.left.atIndex) ∧
      t_store.reg rV = .ptr (addrB r.final.right.atIndex) ∧
      t_store.reg rZ = .ptr addrZ ∧
      t_store.reg rOut = .scalar 0 := by
  have hgi : gi < A.length := hval.2.1.2.trans_le hval.2.2.1
  have hgj : gj < B.length := hval.2.2.2.2.1.2.trans_le hval.2.2.2.2.2
  have htarget : SymBridgeTarget A B z gi gj :=
    symBridgeTarget_of_eval hA_match hB_match left right hgi hgj hgoal hdir
  have hvalE : st.Valid A_eval.length B_eval.length gi gj := by
    simpa only [hA_match.length_eq, hB_match.length_eq] using hval
  obtain ⟨r, hbloop, hrvalid⟩ :=
    DCH.Merger.bridgeLoop_correct A_eval B_eval left right jump hgoal fuel st hvalE hbudget
  have hsymloop : symBridgeLoop A B z jump fuel st = some r :=
    (symBridgeLoop_eq_bridgeLoop_at A_eval B_eval hA_match hB_match left right jump hgoal hdir
      fuel st hval).trans hbloop
  have hfinal := symBridgeLoop_final_valid htarget hval hsymloop
  have hfi : r.final.left.atIndex < A.length := hfinal.1.2.trans_le hfinal.2.2.1
  have hfj : r.final.right.atIndex < B.length := hfinal.2.2.2.1.2.trans_le hfinal.2.2.2.2.2
  have hcontact : BridgeContacts U V
      ((A.node r.final.left.atIndex).point.eval t)
      ((B.node r.final.right.atIndex).point.eval t)
      (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
        ((B.node r.final.right.atIndex).point.eval t)) := by
    have hc := hrvalid.contact
    rw [hA_match.node_eq _ hfi, hB_match.node_eq _ hfj] at hc
    exact hc
  obtain ⟨t_store, hrun, hheap, hu, hv, hz, hout⟩ :=
    ptrBridgeSearchRoutine_runs addrA addrB addrZ A B z jump s hA hB hZ oa ob htarget hval hsymloop
      hU hV hZptr hULo hUHi hVLo hVHi
  exact ⟨r, t_store, hsymloop, hrvalid, hcontact, hrun, hheap, hu, hv, hz, hout⟩

theorem ptrBridgeSearchRoutine_sound
    (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store PtrRegs 10)
    (hA : PtrChainStored s.heap addrA A (jump false))
    (hB : PtrChainStored s.heap addrB B (jump true))
    (hZ : SymSepRow s.heap addrZ z)
    (fuel : ℕ) (st : SearchPosition) (hbudget : st.size < fuel)
    (hU : s.reg rU = .ptr (addrA st.left.atIndex))
    (hV : s.reg rV = .ptr (addrB st.right.atIndex))
    (hZptr : s.reg rZ = .ptr addrZ)
    (hULo : s.reg rULo = (PtrWindow.ofWindow addrA A.length st.left).loPtr)
    (hUHi : s.reg rUHi = (PtrWindow.ofWindow addrA A.length st.left).hiPtr)
    (hVLo : s.reg rVLo = (PtrWindow.ofWindow addrB B.length st.right).loPtr)
    (hVHi : s.reg rVHi = (PtrWindow.ofWindow addrB B.length st.right).hiPtr) :
    ∀ᶠ t in PerturbCmp.levels,
      ∀ {U V : Finset Point} (A_eval : SearchChain U) (B_eval : SearchChain V),
        A.MatchesAt t A_eval → B.MatchesAt t B_eval →
        (∀ x ∈ U, x.1 < z.evalX t) → (∀ x ∈ V, z.evalX t < x.1) →
        z.denomNeZero t →
        ∀ {gi gj : ℕ} {s_t : ℝ},
          BridgeContacts U V (A_eval.node gi).point (B_eval.node gj).point s_t →
          st.Valid A.length B.length gi gj →
          ∃ (r : SearchResult) (t_store : Store PtrRegs 10),
            symBridgeLoop A B z jump fuel st = some r ∧
            r.Valid A_eval B_eval st ∧
            BridgeContacts U V
              ((A.node r.final.left.atIndex).point.eval t)
              ((B.node r.final.right.atIndex).point.eval t)
              (edgeSlope ((A.node r.final.left.atIndex).point.eval t)
                ((B.node r.final.right.atIndex).point.eval t)) ∧
            ptrBridgeSearchRoutine.Runs s t_store
              (ptrSearchStepClock * r.tests + ptrSearchInitClock) s.size ∧
            t_store.heap = s.heap ∧
            t_store.reg rU = .ptr (addrA r.final.left.atIndex) ∧
            t_store.reg rV = .ptr (addrB r.final.right.atIndex) ∧
            t_store.reg rZ = .ptr addrZ ∧
            t_store.reg rOut = .scalar 0 := by
  filter_upwards [directionSym_chain_agrees U_pool A B z hApool hBpool hzpool,
    PerturbCmp.suite_agrees U_pool] with t hdir suite
  intro U V A_eval B_eval hA_match hB_match left right hzden gi gj s_t hgoal hval
  exact ptrBridgeSearchRoutine_sound_at A B z jump A_eval B_eval hA_match hB_match left right
    (orderedX_of_matches hApool hA_match suite.2.2.1)
    (orderedX_of_matches hBpool hB_match suite.2.2.1)
    (hdir A_eval B_eval hA_match hB_match left right hzden)
    addrA addrB addrZ s hA hB hZ hgoal fuel st hval hbudget hU hV hZptr hULo hUHi hVLo hVHi

theorem ptrBridgeSearchRoutine_sound_uniform
    (U_pool : Finset Point) (A B : SymSearchChain) (z : SymSep) (jump : Bypasses)
    (hApool : A.pointsIn U_pool) (hBpool : B.pointsIn U_pool)
    (hzpool : ∀ p ∈ z.points, p ∈ activePool U_pool)
    (addrA addrB : ℕ → ℕ) (addrZ : ℕ) (s : Store PtrRegs 10)
    (hA : PtrChainStored s.heap addrA A (jump false))
    (hB : PtrChainStored s.heap addrB B (jump true))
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
  have hsound := ptrBridgeSearchRoutine_sound U_pool A B z jump hApool hBpool hzpool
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
end DCH.Unified.Merger.PointerBridgeSearch
end
