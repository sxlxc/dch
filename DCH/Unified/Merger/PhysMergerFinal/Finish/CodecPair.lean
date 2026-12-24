module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPaintGuard
import Mathlib.Tactic

/-! The opposite archive retains its suspended searches and ordered payloads. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


namespace Cover
variable (m : Cover S V T H L view left right)
include m

open TwoPhaseEngine
variable {p q : SiteEnd S V H} {tab : CandidateTable S}
  {A : CandidateTable V} {B : CandidateTable T}

theorem back (s : Historical.Sites tab p q) (prior : Opposite (K:=L) A s.bands)
    (before : List.Forall₂ (History.Corresponds τ) (outside prior) ss)
    (old : ∀ z ∈ ss, Stamp.Guards τ V S L z) (B : CandidateTable T) :
    ∃ next : Opposite (K:=L) B (m.sites s).bands,
      List.Forall₂ (History.Corresponds τ) (outside next) ss ∧
      ∀ z ∈ ss, ∀ U P, Stamp.Guards τ T U P z := by
  induction s generalizing ss with
  | done => cases prior;cases before;exact ⟨.done,.nil,by simp⟩
  | @step p q z c tail ih =>
    cases c with
    | forward =>
      cases prior with
      | forward _ _ prev =>
        obtain ⟨rest,ok,guards⟩ := ih prev before old
        exact ⟨.forward _ _ rest,ok,guards⟩
    | reverse e f width sign =>
      cases prior with
      | reverse _ _ a b lo hi cells prev =>
        change List.Forall₂ _ (stored cells ++ Exchange.outside prev) _ at before
        obtain ⟨xs,ys,here,later,rfl⟩ := Border.split_rows before
        obtain ⟨rest,ok,guards⟩ := ih prev later (fun _ h => old _ (List.mem_append_right _ h))
        obtain ⟨d,l,r⟩ := m.straddling width sign
        rw [←lo] at l
        rw [←hi] at r
        let wing := m.wing d
        obtain ⟨next,code,_⟩ := wing.sites_marks (p:=.equality a) (q:=.equality b) l r cells B
        change HeldSites B (.equality (wing.crossing a l)) (.equality (wing.crossing b r)) at next
        have ha : (wing.crossing a l).point = (m.forward e).point := lo
        have hb : (wing.crossing b r).point = (m.forward f).point := hi
        have test := cells_guards (a:=.equality a) (b:=.equality b) wing l r cells here (fun _ h => old _ (List.mem_append_left _ h))
        refine ⟨.reverse _ _ _ _ ha hb next rest,?_,?_⟩
        · exact History.append_rows (Border.aligned_of
            (Border.wing_cells wing cells next code l r here)) ok
        intro z h
        exact (List.mem_append.mp h).elim (test z) (guards z)

theorem pair (old : History.Pair τ S V H L ss us)
    (guards : ∀ z ∈ us, Stamp.Guards τ V S L z) :
    Nonempty (History.Pair τ S T H L ss us) ∧
      ∀ z ∈ us, ∀ U P, Stamp.Guards τ T U P z := by
  obtain ⟨next,ok,tests⟩ := m.back old.archive old.back old.opposite guards
    (storedRows (UpperChain T) rfl)
  exact ⟨⟨m.forward old.e,m.forward old.f,m.across old.i,m.across old.j,
    ⟨m.now,old.strip.lo,old.strip.hi,old.strip.width⟩,
    fun e => old.range (m.backward e),fun i => old.reverseRange (m.previous i),
    m.sites old.archive,next,m.ordinary old.archive old.ordinary,ok⟩,tests⟩

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
