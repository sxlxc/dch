module

public import DCH.Unified.Merger.MergerInit.Place
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def records (I : Inputs) (side : Bool) (ms : List Marker) :=
  place (windows (events I side)) (greedy none ms)

def CandidateSpec (I : Inputs) (side : Bool) (ms : List Marker) (t : Params) :=
  let J := evaluated t I
  List.Forall₂ (Agrees I.points t) ms (candidates (J.side side) (J.side (!side)))

theorem safe_windows {I : Inputs} {side : Bool} {t : Params}
    (h : Aligned I side t) :
    ∀ g ∈ windows (events I side), SafeGap I.points t g := by
  intro g m
  have den {xs bs} (rows : List.Forall₂ (Span t) xs bs) (mem : g ∈ xs) :
      g.denominatorsNeZero t := by
    induction rows with
    | nil => contradiction
    | cons a _ ih =>
      rcases List.mem_cons.mp mem with rfl|p
      · exact a.1
      exact ih p
  have ok := den h.2 m
  exact ⟨⟨fun _ p => windows_pool _ m _ (List.mem_append_left _ p),ok.1⟩,
    ⟨fun _ p => windows_pool _ m _ (List.mem_append_right _ p),ok.2⟩⟩

theorem records_certified {I : Inputs} {side : Bool} {ms : List Marker} (leg : I.Legal)
    (cand : ∀ᶠ t in levels, CandidateSpec I side ms t) :
    let bs := records I side ms
    (∀ g ∈ bs.flatMap Gaps.Band.gaps, ∀ p ∈ g.points, p ∈ activePool I.points) ∧
    ∀ᶠ t in levels, let J := evaluated t I
      Init.Matches t (J.side side) (J.side (!side)) bs := by
  let bs := records I side ms
  suffices h : ∀ᶠ t in levels, let J := evaluated t I
      (∀ g ∈ bs.flatMap Gaps.Band.gaps, SafeGap I.points t g) ∧
      Init.Matches t (J.side side) (J.side (!side)) bs by
    obtain ⟨t,ok⟩ := h.exists
    refine ⟨?_,h.mono fun _ w => w.2⟩
    intro g m p hp
    rcases List.mem_append.mp hp with a|a
    · exact (ok.1 g m).1.1 p a
    exact (ok.1 g m).2.1 p a
  filter_upwards [supported I.points,accurate I.points,events_correct leg side,cand] with t sup cmp gate a
  obtain ⟨hs,C,hc⟩ := sup
  let J := evaluated t I
  have inc := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) leg
  have eq : J = _ := paint t I C hc
  have ok : J.Legal := by rw [eq];exact C.legal inc good _
  have valid : (Inputs.mk (J.side side) (J.side (!side))).Legal := by
    cases side
    · exact ok
    exact ⟨ok.2,ok.1⟩
  have gp : GeneralPosition ((J.side side).toFinset ∪ (J.side (!side)).toFinset : Finset Point) := by
    have all : GeneralPosition J.points := by rw [eq];exact C.gp inc good _
    cases side
    · exact all
    rw [Finset.union_comm];exact all
  have sep : Disjoint (J.side side).toFinset (J.side (!side)).toFinset := by
    have dis : Disjoint J.left.toFinset J.right.toFinset := by rw [eq];exact C.disjoint inc _
    cases side
    · exact dis
    exact dis.symm
  have order : (realBands (J.side side) (J.side (!side))).Pairwise (fun p q => p.2 ≤ q.1) := by
    rw [show J.side side = UpperChain (J.side side).toFinset from valid.1,
      show J.side (!side) = UpperChain (J.side (!side)).toFinset from valid.2]
    exact realBands_order gp sep
  obtain ⟨V,init,rows,sorted,_⟩ := greedy_initial valid cmp a
  have align : Aligned I side t := ⟨gate,GateSpec.windows gate⟩
  obtain ⟨safe,rel⟩ := place_spec V cmp rows sorted (safe_windows align) align.2 order (fun _ _ => rfl)
  exact ⟨safe,fun g m => ⟨(safe g m).1.2,(safe g m).2.2⟩,V,init,rel⟩

end DCH.Unified.Merger.MergerInit
