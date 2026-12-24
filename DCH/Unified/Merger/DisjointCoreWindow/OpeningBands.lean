module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningReanchor
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningOwnership
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalSlice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {x : Data} {z y : SiteData} {h g k f : Heap}
  {zs ys : List SiteData} {a b : Finset ℕ} {d : Bool} {m n : ℕ} {table : ℕ → Cursor.Ends}

open Overlay Historical DisjointCoreTwoPhase
variable {S V T : Finset Point} {H : Finset Shortcut} {τ : Params} {lane : List Loc}
  {tab : CandidateTable S} {p q : SiteEnd S V H} {bands : List (SiteBand S V H)}

theorem of_cell (cell : Cell tab p q)
    (points : z.inner.map (Loc.eval τ) = closedPart (UpperChain S) cell.band.lo cell.band.hi)
    {l : Updated T (discretize T H) H p} {r : Updated T (discretize T H) H q}
    (west : OpenEnd τ false z.lo l) (east : OpenEnd τ true z.hi r) :
    OpenBand τ T cell.band z := by
  refine ⟨points,p,q,?_,l,r,west,east⟩
  cases cell with
  | forward => exact .inl rfl
  | reverse e f => exact .inr ⟨e,f,rfl,rfl,rfl⟩

def Staged (table : ℕ → Cursor.Ends) (lane : List Loc) (T : Finset Point) :
    ℕ → List (SiteBand S V H) → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | n+1, band :: tail => table n = Cursor.bandEnds lane T band ∧ Staged table lane T n tail

theorem Batch.aligned (batch : Batch h table n zs ys m a) (staged : Staged table lane T n bands)
    (before : List.Forall₂ (OpenBand τ T) bands zs) :
    List.Forall₂ (fun band z => OpenBand τ T band z ∧ OpeningStops h lane T band z) bands ys := by
  induction batch generalizing bands with
  | nil => cases before;exact .nil
  | @cons j z y zs ys k l u v ch row _ ih =>
    cases before with
    | @cons band _ _ _ hd tail =>
      obtain ⟨eq,rest⟩ := staged
      obtain ⟨p,q,rd,_⟩ := row.rows
      rw [eq] at rd
      refine .cons ⟨?_,Cursor.stops (next:=first ys) ⟨p,q,rd⟩⟩ (ih rest tail)
      simpa only [OpenBand,ch.payload.1,ch.bounds.1,ch.bounds.2] using hd

/-- Every retained tree has a coloring valid for
the exits of this particular historical cell. -/
def JoinedColors {p q : SiteEnd S V H} : Sites tab p q → List SiteData → Prop
  | .done _, zs => zs = []
  | .step (.forward p q arc _ _) tail, z::zs =>
    (Retained z → ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage ∧
      ExactColors (z:=z) arc.saved.rows.items p.redExit q.blueExit c) ∧ JoinedColors tail zs
  | .step (.reverse ..) tail, _::zs => JoinedColors tail zs
  | .step .., [] => False

theorem Batch.history {sites : Sites tab p q} (batch : Batch h table n zs ys m a)
    (colors : JoinedColors sites zs)
    (rows : sites.bands.Forall₂ (fun band z => OpenBand τ T band z ∧
      OpeningStops h lane T band z) ys) : OpeningHistory τ sites ys := by
  induction sites generalizing n zs ys m a with
  | done =>
    rw [Sites.bands] at rows
    cases rows
    rfl
  | step cell tail ih =>
    rw [Sites.bands] at rows
    cases rows with
    | cons head more =>
      cases batch with
      | cons ch _ rest =>
        cases cell with
        | reverse => exact ih rest colors more
        | forward p q arc =>
          refine ⟨arc.valid.1.points.trans head.1.1.symm,?_,ih rest colors.2 more⟩
          intro cl
          rw [ch.retained cl]
          exact colors.1 (ch.mode cl)

theorem Batch.count {sites : Sites tab p q} {ss : List SiteData}
    (batch : Batch h table n zs ys m a)
    (physical : List.Forall₂ (History.Corresponds τ) (Exchange.inside sites) ss)
    (rows : sites.bands.Forall₂ (OpenBand τ T) ys) :
    zs.length = ss.length + History.reverseCount sites.bands := by
  have len := congrArg List.length batch.addresses
  simp only [List.length_map] at len
  exact len.symm.trans (History.opened_count physical rows)

end DCH.Unified.Merger.DisjointCoreWindow.Opening
