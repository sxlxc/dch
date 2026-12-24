module
public import DCH.Unified.Merger.TwoPhaseEngine.Ownership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open Exchange
variable {S T : Finset Point} {H K : Finset Shortcut} {τ : Params}
  {tab : CandidateTable S} {other : CandidateTable T} {p q : SiteEnd S T H}
  {bs : List (SiteBand S T H)} {sta edit : List SiteData}

/-- A reverse block may contain several archived cells. Each contributes
one header in stored order to the plain spine. -/
def order {bs : List (SiteBand S T H)} : Opposite (K:=K) other bs → List Bool
  | .done => []
  | .forward _ _ tail => false :: order tail
  | .reverse _ _ _ _ _ _ cells tail =>
    List.replicate (stored cells).length true ++ order tail

def Weaves (op : Opposite (K:=K) other bs) (sta edit : List SiteData)
    (rows : List (Bool × SiteData)) :=
  rows.map Prod.fst = order op ∧ stream false rows = sta ∧ stream true rows = edit

theorem weave (sites : Sites tab p q) (op : Opposite (K:=K) other sites.bands)
    (fw : List.Forall₂ (History.Corresponds τ) (inside sites) sta)
    (bw : List.Forall₂ (History.Corresponds τ) (outside op) edit) :
    ∃ rows, Weaves op sta edit rows := by
  induction sites generalizing sta edit with
  | done =>
    cases op;cases fw;cases bw
    exact ⟨[],rfl,rfl,rfl⟩
  | step cell tail ih =>
    cases cell with
    | forward =>
      cases op with
      | forward _ _ rest =>
        cases fw with
        | @cons _ z _ _ _ more =>
          obtain ⟨rows,ord,l,h⟩ := ih rest more bw
          exact ⟨(false,z)::rows,congrArg (false :: ·) ord,congrArg (z :: ·) l,h⟩
    | reverse =>
      cases op with
      | reverse _ _ _ _ _ _ cells rest =>
        change List.Forall₂ (History.Corresponds τ) (stored cells ++ outside rest) edit at bw
        obtain ⟨block,next,rfl,al,more⟩ := Archive.split_rows bw
        obtain ⟨rows,ord,l,h⟩ := ih rest fw more
        refine ⟨block.map (Prod.mk true) ++ rows,?_,?_,?_⟩
        · simp [order,ord,al.length_eq,Function.comp_def,List.map_const']
        · simpa [stream,List.filter_map,Function.comp_def] using l
        simp [stream,List.filter_map,Function.comp_def] at h ⊢
        exact h

theorem Weaves.perm {rows} {op : Opposite (K:=K) other bs} (w : Weaves op sta edit rows) :
    (rows.map Prod.snd).Perm (sta ++ edit) := by
  rw [←w.2.1,←w.2.2]
  exact collect rows

theorem Weaves.unique {xs ys} {op : Opposite (K:=K) other bs}
    (x : Weaves op sta edit xs) (y : Weaves op sta edit ys) : xs = ys := by
  have same := x.1.trans y.1.symm
  have l := x.2.1.trans y.2.1.symm
  have h := x.2.2.trans y.2.2.symm
  clear x y
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons a xs ih =>
    cases ys with
    | nil => cases same
    | cons b ys =>
      rcases a with ⟨d,z⟩
      rcases b with ⟨e,u⟩
      obtain ⟨rfl,ord⟩ := List.cons.inj same
      cases d
      · obtain ⟨rfl,tl⟩ := List.cons.inj l
        exact congrArg (_ :: ·) (ih ord tl h)
      obtain ⟨rfl,tl⟩ := List.cons.inj h
      exact congrArg (_ :: ·) (ih ord l tl)

end DCH.Unified.Merger.TwoPhaseEngine
