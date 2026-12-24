module

public import DCH.Merger.Machine.ScanPivotJoinSource
public import DCH.Splitter.ProbeSaved
import Mathlib.Tactic

/-! A gap handle stores both block lengths and the end fingers. Its activation gives the exact scalar state archived by GapState.activate. The pointer pass is deferred until that cell is visited. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open ProbeTree ProbeTree.Replay ProtectedSearch TreeSplitter

variable {S T V : Finset Point} {K G : Finset Shortcut}
  {p q : PointCertificate S V K} {tab : CandidateTable S} {read : ℝ → SiteInput S}
  {st : PayloadState S} {a b : ℕ} {full : Slice (SiteInput S)}

def Deferred (st : PayloadState S) (a b : ℕ) :=
  ∃guard : Valid st.old a b,st.state=activateBracket guard

def Carried (st : PayloadState S) (a b : ℕ) :=
  Valid st.old a b ∧ valid st.rows.size a b (atPos st.state)

def credit (st : PayloadState S) (a b : ℕ) := limit st.rows.size a b (atPos st.state)

theorem Deferred.carried (h : Deferred st a b) : Carried st a b := by
  obtain ⟨guard,same⟩ := h
  exact ⟨guard,same.symm ▸ (begin_join guard).1⟩

private theorem rebased {n m : ℕ} (size : n=m) {col : ProtectedColoring m}
    (g : Valid col a b) :
    let u := searchCast size col (activateBracket g)
    ∃guard : Valid u.1 a b,u.2=activateBracket guard := by
  subst n
  exact ⟨g,rfl⟩

theorem gap (s : GapState read p q)
    (sep : p.right.1<q.left.1) (rows : SliceRows p.origin q.origin full)
    (frame : CandidateFrame tab p.origin q.origin full)
    (keys : s.keys=full.items.map (fun u => u.p.1))
    (j : SplitterJoin.Closed s.keys) (mode : s.splitter=.joined j) :
    let activated := s.activate sep full rows frame keys
    Deferred activated.saved j.blocks.left.size j.stop ∧
      activated.cell.energy+(j.stop-j.blocks.left.size)≤
        joinedAnswerCredit (.pause s.splitter)+4*full.size+4 := by
  have charge := activate (HeldCell.joined p q read s sep full rows frame keys)
  have same := j.stop_ok
  refine ⟨?_,?_⟩
  · unfold Deferred
    dsimp only [GapState.activate]
    rw [mode]
    exact rebased (GapState.same_size s keys) j.valid.bracket
  · change _+pending s.splitter≤_ at charge
    rw [mode] at charge
    rw [show j.stop-j.blocks.left.size=j.blocks.fresh.length by omega]
    exact charge

variable {heap : Storage} {loc : Point → ℕ} {xs : List ℕ}
  {red blue : Option Point} {col : ProtectedColoring st.rows.size}
  {hm : st.old.Shrinks col} {bits : st.rows.Realizes (fun q => q.test red blue) col}

def source (h : Storage) (xs : List ℕ) := tape h xs.head? xs.getLast?

theorem Window.mapping (win : Window heap loc full xs) : (source heap xs).Maps full.size (row xs) := by
  rw [←win.length]
  exact maps win.segment

def Steps (heap : Storage) (xs : List ℕ) (st : PayloadState S) (red blue : Option Point)
    (a b : ℕ) (start : Bool) (ans : ProbeTree.Junction.Reply Ptr) (work : ℕ) :=
  if start then First (source heap xs) (evaluate heap red blue) st.rows.size a b
    (front (row xs) st.rows.size a b) ans work
  else Run (source heap xs) (evaluate heap red blue) (atPos st.state)
    (tips (row xs) (atPos st.state)) ans work

def opening (st : PayloadState S) (a b : ℕ) (start : Bool) :=
  if start then 64*(b-a)+28 else credit st a b

def Prepared (st : PayloadState S) (a b : ℕ) (start : Bool) :=
  if start then Deferred st a b else Carried st a b

theorem Prepared.carried {start : Bool} (h : Prepared st a b start) : Carried st a b := by
  cases start with
  | false => exact h
  | true => exact Deferred.carried h

theorem work {start : Bool} (win : Window heap loc st.rows xs) (h : Prepared st a b start)
    (hm : st.old.Shrinks col) (bits : st.rows.Realizes (fun q => q.test red blue) col) :
    let f := st.rows.oracle _ col bits
    let out := (st.state.shrink hm).query f
    ∃k,Steps heap xs st red blue a b start (observed (row xs) out.reply) k ∧
      ProbeTree.Junction.retained a b out.reply ∧ k+charged a b out.reply ≤ opening st a b start+44*out.rounds := by
  have marks := win.marks bits
  cases start with
  | false => exact resume_run win.mapping marks h.carried.1 _ h.carried.2 hm _
  | true =>
    obtain ⟨guard,same⟩ := (show Deferred st a b from h)
    rw [same]
    exact first win.mapping marks guard hm _

end DCH.Merger.Physical.PaperReplace.Direct.Junction
